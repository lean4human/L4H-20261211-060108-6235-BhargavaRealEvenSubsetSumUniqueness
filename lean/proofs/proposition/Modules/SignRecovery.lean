import MagnitudeRecovery

noncomputable section
namespace EvenRecovery
open Finset

lemma magNN (s : Bag) : NN (mag s) := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact abs_nonneg _

lemma sameNeg {s t : Bag} (hm : ∀ f, mass s f = mass t f) :
    tot (negs s) = tot (negs t) := by
  have aux (a b : Bag) (he : ∀ f,mass a f = mass b f) :
      tot (negs b) ≤ tot (negs a) := by
    have h : 0 < cnt a (tot (negs a)) :=
      (count_pos _ _).mpr ⟨_,filter_subset _ _,rfl⟩
    rw [cnt,he] at h
    obtain ⟨u,hu,he'⟩ := (count_pos b (tot (negs a))).mp h
    exact (neg_le hu).trans_eq he'
  exact le_antisymm (aux t s (fun f => (hm f).symm)) (aux s t hm)

lemma sameMag {n : ℕ} (he : Even n) {s t : Bag} (hs : good n s) (ht : good n t)
    (hm : ∀ f, mass s f = mass t f) : mag s = mag t := by
  apply recover _ _ (magNN _) (magNN _)
  · rw [mag,mag,card_image_iff.mpr (valid he hs),card_image_iff.mpr (valid he ht),hs.1,ht.1]
  intro x
  have h := hm (fun y => if y - tot (negs s) = x then (1:ℝ) else 0)
  rw [reflect s (valid he hs), reflect t (valid he ht), sameNeg hm] at h
  simpa [cnt] using h

lemma minimum {s a : Bag} (hz : 0 ∉ s) (ha : a ⊆ s)
    (he : tot a = tot (negs s)) : a = negs s := by
  ext x
  rw [negs,mem_filter]
  constructor
  · intro hx
    have hb := neg_le ((erase_subset x a).trans ha)
    have ht : tot (a.erase x) + x = tot a := sum_erase_add _ _ hx
    have hne : x ≠ 0 := by rintro rfl; exact hz (ha hx)
    exact ⟨ha hx,lt_of_le_of_ne (by linarith) hne⟩
  · rintro ⟨hs,hn⟩
    by_contra hx
    have hb := neg_le (insert_subset hs ha)
    have ht : tot (insert x a) = x + tot a := sum_insert hx
    linarith

lemma parNeg {s t : Bag} (hz : 0 ∉ t) (h : sums s = sums t)
    (hn : tot (negs s) = tot (negs t)) (ha : Even (negs s).card) :
    Even (negs t).card := by
  have hh : tot (negs s) ∈ sums s := mem_image.mpr
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),ha⟩,rfl⟩
  rw [h,hn] at hh
  obtain ⟨u,hu,he⟩ := mem_image.mp hh
  obtain ⟨hb,hc⟩ := mem_filter.mp hu
  rwa [minimum hz (mem_powerset.mp hb) he] at hc

lemma flip {s t : Bag} (hm : mag s = mag t) {x : ℝ} (hx : x ∈ s \ t) :
    -x ∈ t := by
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hx
  have h : |x| ∈ mag s := mem_image_of_mem _ hs
  rw [hm] at h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  rcases abs_eq_abs.mp he with rfl|rfl
  · contradiction
  · exact hy

lemma opp {s t : Bag} (hs : Valid s) (hm : mag s = mag t) {x : ℝ} (hx : x ∈ s \ t) :
    -x ∈ t \ s := by
  have he := flip hm hx
  refine mem_sdiff.mpr ⟨he,fun hn => ?_⟩
  have h : -x = x := hs hn (mem_sdiff.mp hx).1 (abs_neg x)
  exact (mem_sdiff.mp hx).2 (h ▸ he)

lemma linked {s t : Bag} (hs : Valid s) (ht : Valid t) (hm : mag s = mag t) :
    (s \ t).image (fun x => -x) = t \ s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact opp hs hm hy
  · intro hx
    exact mem_image.mpr ⟨-x,opp ht hm.symm hx,neg_neg x⟩

lemma sumLinks {s t : Bag} (hs : Valid s) (ht : Valid t) (hm : mag s = mag t)
    (he : tot s = tot t) : tot (s \ t) = 0 := by
  have ho : tot (t \ s) = -tot (s \ t) := by
    rw [← linked hs ht hm,tot,sum_image (fun _ _ _ _ h => neg_injective h)]
    change (∑ x ∈ s \ t, -x) = -(∑ x ∈ s \ t, x)
    rw [← neg_one_mul (∑ x ∈ s \ t, x), Finset.mul_sum]
    simp only [neg_one_mul]
  have h1 : tot (s \ t) + tot (s ∩ t) = tot s := by
    unfold tot; rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have h2 : tot (t \ s) + tot (s ∩ t) = tot t := by
    unfold tot; rw [inter_comm,← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  linarith

lemma negSplit (s t : Bag) : (negs s).card =
    (negs (s \ t)).card + (negs (s ∩ t)).card := by
  have he : negs s = negs (s \ t) ∪ negs (s ∩ t) := by
    ext x; simp [negs]; tauto
  rw [he,card_union_of_disjoint]
  rw [Finset.disjoint_left]
  simp [negs]; tauto

lemma parityLinks {s t : Bag} (hs : Valid s) (ht : Valid t) (hm : mag s = mag t)
    (he : Even (negs s).card ↔ Even (negs t).card) : Even (s \ t).card := by
  have h1 : negs (t \ s) = ((s \ t).filter (fun x => ¬ x < 0)).image (fun x => -x) := by
    rw [← linked hs ht hm,negs,filter_image]
    congr 1
    apply filter_congr
    intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      exact (mem_sdiff.mp hx).2 (by simpa using flip hm hx)
    simp; grind
  have h2 := card_filter_add_card_filter_not (s := s \ t) (fun x => x < 0)
  change (negs (s \ t)).card + _ = _ at h2
  rw [negSplit s t,negSplit t s,inter_comm t s,h1,card_image_of_injective _ neg_injective] at he
  simp only [Nat.even_iff] at he ⊢
  omega

theorem result (n : ℕ) (s t : Bag) (hn : 2 ≤ n) (he : Even n)
    (hs : s.card = n+1) (ht : t.card = n+1) (h1 : (sums s).card = 2^n)
    (h2 : (sums t).card = 2^n) (h : sums s = sums t) : s = t := by
  have gs : good n s := ⟨hs,h1⟩
  have gt : good n t := ⟨ht,h2⟩
  have vs := valid he gs
  have vt := valid he gt
  have hm := sameMass hn he gs gt h
  have hm' := sameMag he gs gt hm
  have hn' := sameNeg hm
  have hz := sumLinks vs vt hm' (sameTotal hn he gs gt h)
  have empty (u : Bag) (hu : u ⊆ s) (hu' : Even u.card) (heq : tot u = 0) : u = ∅ :=
    unique he gs (mem_filter.mpr ⟨mem_powerset.mpr hu,hu'⟩)
      (show (∅ : Bag) ∈ ev s by simp [ev]) (by simpa [tot] using heq)
  have zsame : 0 ∈ s ↔ 0 ∈ t := by
    have hz0 (b : Bag) : 0 ∈ mag b ↔ 0 ∈ b := by simp [mag]
    rw [← hz0 s,← hz0 t,hm']
  have hpar : Even (s \ t).card := by
    by_contra hu
    by_cases hx : 0 ∈ s
    · have ho : 0 ∉ s \ t := by simp [zsame.mp hx]
      have hbad := empty (insert 0 (s \ t)) (insert_subset hx sdiff_subset)
        (by rw [card_insert_of_notMem ho,Nat.even_add_one]; exact hu)
        (by rw [tot,sum_insert ho,zero_add]; exact hz)
      simp at hbad
    · have hy := mt zsame.mpr hx
      exact hu (parityLinks vs vt hm' ⟨parNeg hy h hn',parNeg hx h.symm hn'.symm⟩)
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
    (empty _ sdiff_subset hpar hz)) (by omega)

end EvenRecovery
end
