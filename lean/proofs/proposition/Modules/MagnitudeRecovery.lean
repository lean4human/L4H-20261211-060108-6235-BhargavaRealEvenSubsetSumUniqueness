import EvenMass

noncomputable section
namespace EvenRecovery
open Finset

def cnt (s : Bag) (x : ℝ) := mass s (fun y => if y = x then 1 else 0)
def NN (s : Bag) := ∀ x ∈ s, 0 ≤ x

lemma count_pos (s : Bag) (x : ℝ) : 0 < cnt s x ↔ ∃ a ⊆ s, tot a = x := by
  simp only [cnt,mass,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pos,
    card_pos,Finset.Nonempty,mem_filter,mem_powerset]

lemma nnTot {s : Bag} (hs : NN s) {a : Bag} (ha : a ⊆ s) : 0 ≤ tot a :=
  sum_nonneg (fun x hx => hs x (ha hx))

lemma count_insert {s : Bag} {a : ℝ} (ha : a ∉ s) (x : ℝ) :
    cnt (insert a s) x = cnt s x + cnt s (x-a) := by
  unfold cnt
  rw [mass_insert ha]
  simp only [eq_sub_iff_add_eq',add_comm a]


lemma cancel {s t : Bag} (hs : NN s) (ht : NN t)
    (hc : ∀ x, cnt s x = cnt t x) {a : ℝ} (ha : a ∈ s) (hb : a ∈ t) :
    ∀ x, cnt (s.erase a) x = cnt (t.erase a) x := by

  have neg {u : Bag} (hu : NN u) (x : ℝ) (h : x < 0) : cnt (u.erase a) x = 0 := by
    unfold cnt mass
    apply sum_eq_zero
    intro b hmem
    have hp := nnTot hu ((mem_powerset.mp hmem).trans (erase_subset _ _))
    exact ite_eq_right (ne_of_gt (h.trans_le hp))
  have step (x : ℝ) : cnt (s.erase a) x + cnt (s.erase a) (x-a) =
      cnt (t.erase a) x + cnt (t.erase a) (x-a) := by
    rw [← count_insert (notMem_erase a s), ← count_insert (notMem_erase a t),
      insert_erase ha,insert_erase hb,hc]
  intro x
  rcases (hs a ha).eq_or_lt with h0|hp
  · have h := step x
    rw [← h0,sub_zero] at h
    rw [← h0]
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (x/a)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    rw [neg hs x hn,neg ht x hn]
  | succ n ih =>
    push_cast at hn
    have h := step x
    rw [ih (x-a) (by linarith)] at h
    exact add_right_cancel h

lemma oneSmall {s t : Bag} (ht : NN t)
    (hc : ∀ x, cnt s x = cnt t x) {a : ℝ} (ha : a ∈ s) (hp : 0 < a) :
    ∃ x ∈ t, 0 < x ∧ x ≤ a := by
  have h : 0 < cnt s a := (count_pos _ _).mpr ⟨{a},singleton_subset_iff.mpr ha,by simp [tot]⟩
  rw [hc] at h
  obtain ⟨u,hu,he⟩ := (count_pos _ _).mp h
  have hx : ∃ x ∈ u, 0 < x := by
    by_contra! h0
    have hz : tot u ≤ 0 := sum_nonpos h0
    linarith
  obtain ⟨x,hx,hpos⟩ := hx
  exact ⟨x,hu hx,hpos, (single_le_sum (f := id) (fun y hy => ht y (hu hy)) hx).trans_eq he⟩

lemma recover (s t : Bag) (hs : NN s) (ht : NN t) (he : s.card = t.card)
    (hc : ∀ x, cnt s x = cnt t x) : s = t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    let u := (s ∪ t).filter (fun x => 0 < x)
    by_cases hu : u.Nonempty
    · let a := u.min' hu
      obtain ⟨ha,hp⟩ := mem_filter.mp (show a ∈ u from min'_mem u hu)
      have hst : a ∈ s ∧ a ∈ t := by
        rcases mem_union.mp ha with h|h
        · obtain ⟨x,hx,hx',hle⟩ := oneSmall ht hc h hp
          have hax : a ≤ x := min'_le _ _ (mem_filter.mpr ⟨mem_union_right _ hx,hx'⟩)
          exact ⟨h,hax.antisymm hle ▸ hx⟩
        · obtain ⟨x,hx,hx',hle⟩ := oneSmall hs (fun x => (hc x).symm) h hp
          have hax : a ≤ x := min'_le _ _ (mem_filter.mpr ⟨mem_union_left _ hx,hx'⟩)
          exact ⟨hax.antisymm hle ▸ hx,h⟩
      have hh := ih (s.erase a) (erase_ssubset hst.1) (t.erase a)
        (fun x hx => hs x (mem_of_mem_erase hx)) (fun x hx => ht x (mem_of_mem_erase hx))
        (by rw [card_erase_of_mem hst.1,card_erase_of_mem hst.2,he])
        (cancel hs ht hc hst.1 hst.2)
      exact (insert_erase hst.1).symm.trans ((congrArg (insert a) hh).trans (insert_erase hst.2))
    · have hz (x : ℝ) (hx : x ∈ s ∪ t) : x = 0 := by
        have hnn : 0 ≤ x := (mem_union.mp hx).elim (hs x) (ht x)
        exact le_antisymm (le_of_not_gt fun h => hu ⟨x,mem_filter.mpr ⟨hx,h⟩⟩) hnn
      apply eq_of_subset_of_card_le _ he.ge
      intro x hx
      obtain ⟨y,hy⟩ := card_pos.mp (show 0<t.card by rw [← he]; exact card_pos.mpr ⟨x,hx⟩)
      rwa [(hz x (mem_union_left _ hx)).trans (hz y (mem_union_right _ hy)).symm]

end EvenRecovery
end
