import Mathlib

noncomputable section
namespace EvenRecovery
open Finset

abbrev Bag := Finset ℝ
def tot (s : Bag) := ∑ x ∈ s,x
def ev (s : Bag) := s.powerset.filter (fun a => Even a.card)
def od (s : Bag) := s.powerset.filter (fun a => ¬ Even a.card)
noncomputable def sums (s : Bag) := (ev s).image tot

lemma complement (s : Bag) (hs : ¬ Even s.card) (f : Bag → ℝ) :
    ∑ a ∈ od s, f a = ∑ a ∈ ev s, f (s \ a) := by
  symm
  apply sum_bij' (fun a _ => s \ a) (fun a _ => s \ a)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h := mem_powerset.mp ha
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
    rw [card_sdiff_of_subset h]
    have := card_le_card h
    rw [Nat.even_iff] at he hs ⊢
    omega
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h := mem_powerset.mp ha
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
    rw [card_sdiff_of_subset h]
    have := card_le_card h
    rw [Nat.even_iff] at he hs ⊢
    omega
  · intro a ha; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ha).1)
  · intro a ha; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ha).1)
  · intros; rfl

lemma join (s : Bag) (f : Bag → ℝ) :
    (∑ a ∈ ev s, f a) + (∑ a ∈ od s, f a) = ∑ a ∈ s.powerset, f a :=
  sum_filter_add_sum_filter_not _ _ _

lemma ev_card (s : Bag) (hs : ¬ Even s.card) {n : ℕ} (hc : s.card = n+1) :
    (ev s).card = 2^n := by
  have h := join s (fun _ => 1)
  rw [complement s hs] at h
  simp [card_powerset,hc,pow_succ] at h
  exact_mod_cast (show ((ev s).card:ℝ) = 2^n by linarith)

lemma ev_insert {s : Bag} {x : ℝ} (hx : x ∉ s) :
    ∑ a ∈ ev (insert x s), tot a = (∑ a ∈ s.powerset, tot a) + (od s).card * x := by
  rw [ev,sum_filter,sum_powerset_insert hx, ← join s tot]
  change (∑ a ∈ s.powerset, if Even a.card then tot a else 0) + _ = _
  rw [← sum_filter]
  change (∑ a ∈ ev s, tot a) + _ = _
  rw [add_assoc]
  congr 1
  rw [show ((od s).card:ℝ) * x = ∑ _a ∈ od s, x by simp, ← sum_add_distrib,od,sum_filter]
  apply sum_congr rfl
  intro a ha
  have hn := notMem_mono (mem_powerset.mp ha) hx
  simp [card_insert_of_notMem hn,Nat.even_add_one,tot,sum_insert hn,add_comm]

lemma od_card (s : Bag) (hs : s.Nonempty) :
    (od s).card * 2 = 2^s.card := by
  obtain ⟨x,hx⟩ := hs
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert y s hy ih =>
    have he := sum_powerset_insert hy (fun a => if ¬Even a.card then (1:ℕ) else 0)
    have hj : ∑ a ∈ s.powerset, (if ¬Even (insert y a).card then 1 else 0) =
        ∑ a ∈ s.powerset, (if Even a.card then 1 else 0) := by
      apply sum_congr rfl
      intro a ha
      simp [card_insert_of_notMem (notMem_mono (mem_powerset.mp ha) hy),Nat.even_add_one]
    rw [hj,add_comm] at he
    have ho := sum_filter_add_sum_filter_not s.powerset (fun a => Even a.card) (fun _ => (1:ℕ))
    simp only [← sum_filter] at he
    rw [ho] at he
    simp [card_insert_of_notMem hy,pow_succ,od] at he ⊢
    omega

lemma total (s : Bag) :
    2 * (∑ a ∈ s.powerset,tot a) = (2:ℝ)^s.card * tot s := by
  induction s using Finset.induction_on with
  | empty => simp [tot]
  | @insert x s hx ih =>
    rw [sum_powerset_insert hx,card_insert_of_notMem hx,pow_succ]
    have he : (∑ a ∈ s.powerset,tot (insert x a)) = (2:ℝ)^s.card*x + ∑ a ∈ s.powerset,tot a := by
      rw [← show (∑ _a ∈ s.powerset,x) = (2:ℝ)^s.card*x by simp,← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      exact sum_insert (notMem_mono (mem_powerset.mp ha) hx)
    rw [he,show tot (insert x s) = x+tot s from sum_insert hx]
    linear_combination 2*ih

lemma evenTotal {n : ℕ} (hn : 2 ≤ n) (s : Bag) (hs : s.card = n+1) :
    2 * (∑ a ∈ ev s,tot a) = (2:ℝ)^n * tot s := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<s.card by omega)
  let t := s.erase x
  have ht : t.card = n := by unfold t; rw [card_erase_of_mem hx,hs]; omega
  have he : s = insert x t := (insert_erase hx).symm
  have hu : x ∉ t := notMem_erase _ _
  have hc : ((od t).card:ℝ)*2 = 2^n := by
    rw [← ht]; exact_mod_cast od_card t (card_pos.mp (by omega))
  have ha := total t
  rw [ht] at ha
  rw [he,ev_insert hu,show tot (insert x t) = x+tot t from sum_insert hu]
  linear_combination ha+x*hc

def good (n : ℕ) (s : Bag) := s.card = n+1 ∧ (sums s).card = 2^n

lemma unique {n : ℕ} (he : Even n) {s : Bag} (hs : good n s) :
    Set.InjOn tot ↑(ev s) := by
  have h := ev_card s (by rw [hs.1,Nat.even_add_one]; tauto) hs.1
  exact card_image_iff.mp (hs.2.trans h.symm)

lemma sameE {n : ℕ} (he : Even n) {s t : Bag} (hs : good n s) (ht : good n t)
    (h : sums s = sums t) (f : ℝ → ℝ) :
    ∑ a ∈ ev s,f (tot a) = ∑ a ∈ ev t,f (tot a) := by
  rw [← sum_image (unique he hs),← sum_image (unique he ht)]
  exact congrArg (fun z : Bag => ∑ x ∈ z,f x) h

lemma sameTotal {n : ℕ} (hn : 2 ≤ n) (he : Even n) {s t : Bag} (hs : good n s) (ht : good n t)
    (h : sums s = sums t) : tot s = tot t := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
  rw [← evenTotal hn s hs.1,← evenTotal hn t ht.1]
  exact congrArg (fun z : ℝ => 2*z) (sameE he hs ht h id)

def negs (s : Bag) := s.filter (fun x => x<0)
def mag (s : Bag) := s.image (fun x => |x|)
def mass (s : Bag) (f : ℝ → ℝ) := ∑ a ∈ s.powerset, f (tot a)
def Valid (s : Bag) := Set.InjOn (fun x : ℝ => |x|) ↑s

lemma mass_insert {x : ℝ} {s : Bag} (hx : x ∉ s) (f : ℝ → ℝ) :
    mass (insert x s) f = mass s f + mass s (fun t => f (x+t)) := by
  unfold mass
  rw [sum_powerset_insert hx]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [tot,sum_insert (notMem_mono (mem_powerset.mp ha) hx)]
  rfl

lemma reflect (s : Bag) (hv : Valid s) (f : ℝ → ℝ) :
    mass s f = mass (mag s) (fun t => f (tot (negs s)+t)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [mag,negs,tot]
  | @insert x s hx ih =>
    have ht : Valid s := Set.InjOn.mono (show (↑s : Set ℝ) ⊆ ↑(insert x s) by simp) hv
    have ha : |x| ∉ mag s := by
      rintro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hx ((hv (by simp [hy]) (by simp) he) ▸ hy)
    rw [mass_insert hx,show mag (insert x s) = insert |x| (mag s) by simp [mag],mass_insert ha,ih ht,ih ht]
    have hn : x ∉ negs s := fun h => hx (mem_filter.mp h).1
    by_cases hs : x < 0
    · have he : tot (negs (insert x s)) = x + tot (negs s) := by
        rw [negs,filter_insert,ite_eq_left hs]; exact sum_insert hn
      rw [he,abs_of_neg hs,add_comm]
      congr 1 <;> apply congrArg (mass (mag s)) <;> funext t <;> congr 1 <;> ring
    · have he : negs (insert x s) = negs s := by rw [negs,filter_insert,ite_eq_right hs]; rfl
      rw [he,abs_of_nonneg (le_of_not_gt hs)]
      congr 1
      apply congrArg (mass (mag s))
      funext t
      simp [add_left_comm]

lemma valid {n : ℕ} (he : Even n) {s : Bag} (hs : good n s) : Valid s := by
  intro x hx y hy h
  change |x| = |y| at h
  rcases abs_eq_abs.mp h with ha|ha
  · exact ha
  by_contra hne
  have ht : ({x,y} : Bag) ∈ ev s := by
    simp [ev,hne,insert_subset_iff,show x ∈ s from hx,show y ∈ s from hy]
  have hz := unique he hs ht (show (∅ : Bag) ∈ ev s by simp [ev])
    (by simp [tot,hne]; linarith)
  simp at hz

lemma sameMass {n : ℕ} (hn : 2 ≤ n) (he : Even n) {s t : Bag}
    (hs : good n s) (ht : good n t) (h : sums s = sums t) (f : ℝ → ℝ) :
    mass s f = mass t f := by
  have aux (u : Bag) (hu : u.card = n+1) :
      mass u f = (∑ a ∈ ev u,f (tot a)) + ∑ a ∈ ev u,f (tot u - tot a) := by
    rw [mass,← join,complement u (by rw [hu,Nat.even_add_one]; tauto)]
    congr 1
    apply sum_congr rfl
    intro a ha
    rw [tot,sum_sdiff_eq_sub (mem_powerset.mp (mem_filter.mp ha).1)]
    rfl
  rw [aux s hs.1,aux t ht.1,sameTotal hn he hs ht h,sameE he hs ht h f]
  exact congrArg (fun x => (∑ a ∈ ev t,f (tot a)) + x)
    (sameE he hs ht h (fun z => f (tot t-z)))

lemma neg_le {s a : Bag} (ha : a ⊆ s) : tot (negs s) ≤ tot a := by
  have h : tot (negs s) ≤ tot (negs a) := by
    have ht : negs a ⊆ negs s := filter_subset_filter _ ha
    unfold tot
    rw [← sum_sdiff ht,add_le_iff_nonpos_left]
    exact sum_nonpos (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2.le)
  refine h.trans ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro x hx hn
  exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hx,h⟩))

end EvenRecovery
end
