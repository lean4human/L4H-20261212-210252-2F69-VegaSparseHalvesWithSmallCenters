import Target

open Classical

private noncomputable def dirEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

private lemma two_mul_induce_edgeSet_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    2 * (G.induce (↑S : Set (Fin n))).edgeSet.ncard = dirEdges G S := by
  classical
  let H := G.induce (↑S : Set (Fin n))
  have hnc : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  have hhand : ∑ v : (↑S : Set (Fin n)), H.degree v = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  rw [← hhand]
  unfold dirEdges
  have hcard : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  have hsum : ∑ v : (↑S : Set (Fin n)), H.degree v =
      ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_filter]
      exact ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hv.2, rfl⟩
  exact hsum

private lemma hasSparseHalf_of_dirEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n)) (hcard : S.card = n / 2) (hedge : 25 * dirEdges G S ≤ n ^ 2) :
    HasSparseHalf G := by
  refine ⟨S, hcard, ?_⟩
  have h := two_mul_induce_edgeSet_ncard G S
  omega

private lemma dirEdges_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : dirEdges G S ≤ dirEdges G T := by
  unfold dirEdges
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

private lemma dirEdges_eq_zero_of_card_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    {S : Finset (Fin n)} (hS : S.card ≤ 1) : dirEdges G S = 0 := by
  unfold dirEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hadj
  rw [Finset.mem_product] at hp
  have heq : p.1 = p.2 := Finset.card_le_one.mp hS p.1 hp.1 p.2 hp.2
  exact G.loopless.irrefl p.1 (heq ▸ hadj)

private lemma choose_two_identity (c m : ℕ) (hm : 2 ≤ m) (hcm : m ≤ c) :
    Nat.choose c m * (m * (m - 1)) = Nat.choose (c - 2) (m - 2) * (c * (c - 1)) := by
  have e1 : c * Nat.choose (c - 1) (m - 1) = Nat.choose c m * m := by
    have := Nat.add_one_mul_choose_eq (c - 1) (m - 1)
    have hc1 : c - 1 + 1 = c := by omega
    have hm1 : m - 1 + 1 = m := by omega
    rw [hc1, hm1] at this
    linarith
  have e2 : (c - 1) * Nat.choose (c - 2) (m - 2) = Nat.choose (c - 1) (m - 1) * (m - 1) := by
    have := Nat.add_one_mul_choose_eq (c - 2) (m - 2)
    have hc2 : c - 2 + 1 = c - 1 := by omega
    have hm2 : m - 2 + 1 = m - 1 := by omega
    rw [hc2, hm2] at this
    linarith
  calc Nat.choose c m * (m * (m - 1))
      = (Nat.choose c m * m) * (m - 1) := by ring
    _ = c * (Nat.choose (c - 1) (m - 1) * (m - 1)) := by rw [← e1]; ring
    _ = c * ((c - 1) * Nat.choose (c - 2) (m - 2)) := by rw [← e2]
    _ = Nat.choose (c - 2) (m - 2) * (c * (c - 1)) := by ring

private lemma exists_subset_averaging {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (m : ℕ) (hm : m ≤ C.card) :
    ∃ S ⊆ C, S.card = m ∧
      C.card * (C.card - 1) * dirEdges G S ≤ m * (m - 1) * dirEdges G C := by
  classical
  by_cases hm2 : m < 2
  · obtain ⟨S, hSC, hSc⟩ := Finset.exists_subset_card_eq hm
    refine ⟨S, hSC, hSc, ?_⟩
    rw [dirEdges_eq_zero_of_card_le_one G (by omega)]
    simp
  have hm2' : 2 ≤ m := by omega
  have hsum : ∑ S ∈ C.powersetCard m, dirEdges G S =
      Nat.choose (C.card - 2) (m - 2) * dirEdges G C := by
    unfold dirEdges
    calc ∑ S ∈ C.powersetCard m, ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card
        = ∑ S ∈ C.powersetCard m, ∑ p ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2),
            if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_powersetCard] at hS
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_product]
          constructor
          · intro hp
            exact ⟨⟨⟨hS.1 hp.1.1, hS.1 hp.1.2⟩, hp.2⟩, hp.1.1, hp.1.2⟩
          · intro hp
            exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1.2⟩
      _ = ∑ p ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2),
            ∑ S ∈ C.powersetCard m, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2), Nat.choose (C.card - 2) (m - 2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_product] at hp
          have hne : p.1 ≠ p.2 := G.ne_of_adj hp.2
          rw [Finset.sum_boole, Nat.cast_id]
          have hbij : ((C.powersetCard m).filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card =
              ((C.erase p.1).erase p.2 |>.powersetCard (m - 2)).card := by
            refine Finset.card_bij (fun S _ => (S.erase p.1).erase p.2) ?_ ?_ ?_
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [Finset.mem_erase] at hx ⊢
                exact ⟨hx.1, hx.2.1, hS.1.1 hx.2.2⟩
              · have hp2 : p.2 ∈ S.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, hS.2.2⟩
                rw [Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem hS.2.1, hS.1.2]
                omega
            · intro S₁ hS₁ S₂ hS₂ heq
              simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
              ext x
              by_cases hx1 : x = p.1
              · subst hx1; exact ⟨fun _ => hS₂.2.1, fun _ => hS₁.2.1⟩
              by_cases hx2 : x = p.2
              · subst hx2; exact ⟨fun _ => hS₂.2.2, fun _ => hS₁.2.2⟩
              have hmem := Finset.ext_iff.mp heq x
              simp only [Finset.mem_erase, hx1, hx2, ne_eq, not_false_eq_true, true_and] at hmem
              exact hmem
            · intro T hT
              rw [Finset.mem_powersetCard] at hT
              refine ⟨insert p.1 (insert p.2 T), ?_, ?_⟩
              · have hp1T : p.1 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
                have hp2T : p.2 ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
                simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or,
                  or_true, and_self, and_true]
                refine ⟨?_, ?_⟩
                · intro x hx
                  simp only [Finset.mem_insert] at hx
                  rcases hx with rfl | rfl | hx
                  · exact hp.1.1
                  · exact hp.1.2
                  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hT.1 hx))
                · rw [Finset.card_insert_of_notMem (by simp [hne, hp1T]),
                      Finset.card_insert_of_notMem hp2T, hT.2]
                  omega
              · ext x
                simp only [Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro ⟨hx2, hx1, rfl | rfl | hx⟩
                  · exact absurd rfl hx1
                  · exact absurd rfl hx2
                  · exact hx
                · intro hx
                  have h1 : x ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 hx)).2).1
                  have h2 : x ≠ p.2 := (Finset.mem_erase.mp (hT.1 hx)).1
                  exact ⟨h2, h1, Or.inr (Or.inr hx)⟩
          rw [hbij, Finset.card_powersetCard]
          have hp2C : p.2 ∈ C.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, hp.1.2⟩
          rw [Finset.card_erase_of_mem hp2C, Finset.card_erase_of_mem hp.1.1]
          have hsub : C.card - 1 - 1 = C.card - 2 := by omega
          rw [hsub]
      _ = Nat.choose (C.card - 2) (m - 2) * ((C ×ˢ C).filter (fun p => G.Adj p.1 p.2)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpos : 0 < (C.powersetCard m).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hm
  have hex : ∃ S ∈ C.powersetCard m,
      (C.powersetCard m).card * dirEdges G S ≤ ∑ T ∈ C.powersetCard m, dirEdges G T := by
    by_contra hall
    have hall' : ∀ S ∈ C.powersetCard m,
        ∑ T ∈ C.powersetCard m, dirEdges G T < (C.powersetCard m).card * dirEdges G S := by
      intro S hS
      exact lt_of_not_ge (fun h => hall ⟨S, hS, h⟩)
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos) hall'
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨S, hS, hSle⟩ := hex
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.card_powersetCard, hsum] at hSle
  refine ⟨S, hS.1, hS.2, ?_⟩
  have hid := choose_two_identity C.card m hm2' hm
  have hch_pos : 0 < Nat.choose C.card m := Nat.choose_pos hm
  have hmul : Nat.choose C.card m * (C.card * (C.card - 1) * dirEdges G S) ≤
      Nat.choose C.card m * (m * (m - 1) * dirEdges G C) := by
    calc Nat.choose C.card m * (C.card * (C.card - 1) * dirEdges G S)
        = (C.card * (C.card - 1)) * (Nat.choose C.card m * dirEdges G S) := by ring
      _ ≤ (C.card * (C.card - 1)) * (Nat.choose (C.card - 2) (m - 2) * dirEdges G C) :=
          Nat.mul_le_mul_left _ hSle
      _ = (Nat.choose (C.card - 2) (m - 2) * (C.card * (C.card - 1))) * dirEdges G C := by ring
      _ = (Nat.choose C.card m * (m * (m - 1))) * dirEdges G C := by rw [← hid]
      _ = Nat.choose C.card m * (m * (m - 1) * dirEdges G C) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hch_pos

-- Stage 2: Discrete Andrasfai sparse-half lemma

private def cdist (K a b : ℕ) : ℕ := (b + K - a) % K

private lemma mod_eq_sub_of_ge {x M : ℕ} (h1 : M ≤ x) (h2 : x < 2 * M) : x % M = x - M := by
  have hx : x = (x - M) + M := by omega
  conv_lhs => rw [hx]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cdist_add_symm {K a b : ℕ} (ha : a < K) (hb : b < K) (hab : a ≠ b) :
    cdist K a b + cdist K b a = K := by
  unfold cdist
  by_cases h : a < b
  · have h1 : (b + K - a) % K = b - a := by
      rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
    have h2 : (a + K - b) % K = K - (b - a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, h2]; omega
  · have h1 : (b + K - a) % K = K - (a - b) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : (a + K - b) % K = a - b := by
      rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
    rw [h1, h2]; omega


private lemma andrasfai_case2 (i m α : ℕ) (hi : 2 ≤ i) (hm : 1 ≤ m)
    (hα_lt : α < m) (hα_ge : 4 * m ≤ 5 * α)
    (hMpos : 0 < 2 * m)
    (pt : Fin (2 * m) → ℕ → Fin (2 * m))
    (hpt_def : ∀ s t, pt s t = ⟨(s.val + t) % (2 * m), Nat.mod_lt _ hMpos⟩)
    (hpt_zero : ∀ s, pt s 0 = s)
    (uc : Fin (2 * m) → ℕ → ℕ)
    (huc_mono : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < 2 * m → uc s t₁ ≤ uc s t₂)
    (huc_shift : ∀ s t₁ t₂, t₁ + t₂ < 2 * m →
      uc (pt s t₁) t₂ - uc (pt s t₁) 0 = uc s (t₁ + t₂) - uc s t₁)
    (adj : Fin (2 * m) → Fin (2 * m) → Prop)
    (hadj_symm : ∀ a b, adj a b ↔ adj b a)
    (huc_adj : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < 2 * m →
      (adj (pt s t₁) (pt s t₂) ↔ i ≤ uc s t₂ - uc s t₁ ∧ uc s t₂ - uc s t₁ ≤ 2 * i - 1))
    (harc_adj : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < m →
      (adj (pt s t₁) (pt s t₂) ↔ i ≤ uc s t₂ - uc s t₁))
    (hspan_le : ∀ s, uc s (m - 1) - uc s 0 ≤ 2 * i - 1)
    (hIndep_of_span : ∀ s len, 1 ≤ len → len ≤ 2 * m → uc s (len - 1) - uc s 0 < i →
      ∀ x ∈ (Finset.range len).image (pt s), ∀ y ∈ (Finset.range len).image (pt s), ¬ adj x y)
    (hα_max : ∀ s len, len ≤ 2 * m →
      (∀ x ∈ (Finset.range len).image (pt s), ∀ y ∈ (Finset.range len).image (pt s), ¬ adj x y) →
      len ≤ α)
    (s₀ : Fin (2 * m))
    (hs₀ : ∀ x ∈ (Finset.range α).image (pt s₀), ∀ y ∈ (Finset.range α).image (pt s₀), ¬ adj x y)
    (hdense : ∀ s : Fin (2 * m), 4 * m ^ 2 <
      25 * (((Finset.range m).image (pt s) ×ˢ (Finset.range m).image (pt s)).filter (fun p => adj p.1 p.2)).card) :
    False := by
  classical
  let M := 2 * m
  let arc : Fin M → ℕ → Finset (Fin M) := fun s len => (Finset.range len).image (pt s)
  let L₀ := (Finset.range α).filter (fun t => adj (pt s₀ t) (pt s₀ (m - 1)))
  have hL₀_bound : 5 * L₀.card + 10 * (m - α) > 4 * m := by
    have hedge1 : ((arc s₀ m ×ˢ arc s₀ m).filter (fun p => adj p.1 p.2)).card ≤
        2 * (L₀.card * (m - α)) := by
      have hsub : (arc s₀ m ×ˢ arc s₀ m).filter (fun p => adj p.1 p.2) ⊆
          (L₀.image (pt s₀) ×ˢ (Finset.Ico α m).image (pt s₀)) ∪
          ((Finset.Ico α m).image (pt s₀) ×ˢ L₀.image (pt s₀)) := by
        rintro ⟨a, b⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        simp only [arc, Finset.mem_image, Finset.mem_range] at hp
        obtain ⟨⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩, hadj⟩ := hp
        by_cases h12 : t₁ ≤ t₂
        · have hspan12 : i ≤ uc s₀ t₂ - uc s₀ t₁ := (harc_adj s₀ t₁ t₂ h12 ht₂).mp hadj
          have hmono2 : uc s₀ t₂ ≤ uc s₀ (m - 1) := huc_mono s₀ t₂ (m - 1) (by omega) (by omega)
          have hspan1m : i ≤ uc s₀ (m - 1) - uc s₀ t₁ := by omega
          have hspan01 : uc s₀ t₁ - uc s₀ 0 < i := by
            have hle := hspan_le s₀
            have hm1 := huc_mono s₀ 0 t₁ (Nat.zero_le _) (by omega)
            omega
          have ht1_lt_α : t₁ < α := by
            have hind := hIndep_of_span s₀ (t₁ + 1) (by omega) (by omega) (by simpa using hspan01)
            have := hα_max s₀ (t₁ + 1) (by omega) hind
            omega
          have ht2_ge_α : α ≤ t₂ := by
            by_contra hlt
            exact hs₀ (pt s₀ t₁) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht1_lt_α))
              (pt s₀ t₂) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) hadj
          apply Finset.mem_union_left
          rw [Finset.mem_product]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ht1_lt_α, (harc_adj s₀ t₁ (m - 1) (by omega) (by omega)).mpr hspan1m⟩),
            Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨ht2_ge_α, ht₂⟩)⟩
        · have h21 : t₂ ≤ t₁ := by omega
          have hadj' : adj (pt s₀ t₂) (pt s₀ t₁) := (hadj_symm _ _).mp hadj
          have hspan21 : i ≤ uc s₀ t₁ - uc s₀ t₂ := (harc_adj s₀ t₂ t₁ h21 ht₁).mp hadj'
          have hmono1 : uc s₀ t₁ ≤ uc s₀ (m - 1) := huc_mono s₀ t₁ (m - 1) (by omega) (by omega)
          have hspan2m : i ≤ uc s₀ (m - 1) - uc s₀ t₂ := by omega
          have hspan02 : uc s₀ t₂ - uc s₀ 0 < i := by
            have hle := hspan_le s₀
            have hm2 := huc_mono s₀ 0 t₂ (Nat.zero_le _) (by omega)
            omega
          have ht2_lt_α : t₂ < α := by
            have hind := hIndep_of_span s₀ (t₂ + 1) (by omega) (by omega) (by simpa using hspan02)
            have := hα_max s₀ (t₂ + 1) (by omega) hind
            omega
          have ht1_ge_α : α ≤ t₁ := by
            by_contra hlt
            exact hs₀ (pt s₀ t₂) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht2_lt_α))
              (pt s₀ t₁) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) hadj'
          apply Finset.mem_union_right
          rw [Finset.mem_product]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨ht1_ge_α, ht₁⟩),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ht2_lt_α, (harc_adj s₀ t₂ (m - 1) (by omega) (by omega)).mpr hspan2m⟩)⟩
      calc ((arc s₀ m ×ˢ arc s₀ m).filter (fun p => adj p.1 p.2)).card
          ≤ ((L₀.image (pt s₀) ×ˢ (Finset.Ico α m).image (pt s₀)) ∪
             ((Finset.Ico α m).image (pt s₀) ×ˢ L₀.image (pt s₀))).card := Finset.card_le_card hsub
        _ ≤ (L₀.image (pt s₀) ×ˢ (Finset.Ico α m).image (pt s₀)).card +
            ((Finset.Ico α m).image (pt s₀) ×ˢ L₀.image (pt s₀)).card := Finset.card_union_le _ _
        _ ≤ L₀.card * (Finset.Ico α m).card + (Finset.Ico α m).card * L₀.card := by
            simp only [Finset.card_product]
            exact Nat.add_le_add (Nat.mul_le_mul Finset.card_image_le Finset.card_image_le)
              (Nat.mul_le_mul Finset.card_image_le Finset.card_image_le)
        _ = 2 * (L₀.card * (m - α)) := by rw [Nat.card_Ico]; ring
    have hds := hdense s₀
    nlinarith [sq_nonneg ((L₀.card : ℤ) - 2 * ((m - α : ℕ) : ℤ))]
  let s₁ := pt s₀ (m + α)
  let R₀ := (Finset.range α).filter (fun t => adj (pt s₀ (m + α)) (pt s₀ t))
  have hR₀_bound : 5 * R₀.card + 10 * (m - α) > 4 * m := by
    have hedge2 : ((arc s₁ m ×ˢ arc s₁ m).filter (fun p => adj p.1 p.2)).card ≤
        2 * (R₀.card * (m - α)) := by
      let R_idx := (Finset.Ico (m - α) m).filter (fun t => adj (pt s₁ 0) (pt s₁ t))
      have hRcard : R_idx.card = R₀.card := by
        refine Finset.card_bij (fun t _ => t - (m - α)) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_Ico] at ht
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have heq : pt s₁ t = pt s₀ (t - (m - α)) := by
            ext; simp only [s₁, hpt_def, Nat.mod_add_mod]
            have : s₀.val + (m + α) + t = (s₀.val + (t - (m - α))) + 2 * m := by omega
            rw [this, Nat.add_mod_right]
          have h0 : pt s₁ 0 = pt s₀ (m + α) := hpt_zero s₁
          rw [h0, heq] at ht
          exact ht.2
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
          omega
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          refine ⟨t + (m - α), ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have heq : pt s₁ (t + (m - α)) = pt s₀ t := by
            ext; simp only [s₁, hpt_def, Nat.mod_add_mod]
            have : s₀.val + (m + α) + (t + (m - α)) = (s₀.val + t) + 2 * m := by omega
            rw [this, Nat.add_mod_right]
          rw [hpt_zero s₁, heq]
          exact ht.2
      have hsub : (arc s₁ m ×ˢ arc s₁ m).filter (fun p => adj p.1 p.2) ⊆
          ((Finset.range (m - α)).image (pt s₁) ×ˢ R_idx.image (pt s₁)) ∪
          (R_idx.image (pt s₁) ×ˢ (Finset.range (m - α)).image (pt s₁)) := by
        rintro ⟨a, b⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        simp only [arc, Finset.mem_image, Finset.mem_range] at hp
        obtain ⟨⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩, hadj⟩ := hp
        have hmem_α : ∀ t, m - α ≤ t → t < m → pt s₁ t ∈ arc s₀ α := by
          intro t h1 h2
          have heq : pt s₁ t = pt s₀ (t - (m - α)) := by
            ext; simp only [s₁, hpt_def, Nat.mod_add_mod]
            have : s₀.val + (m + α) + t = (s₀.val + (t - (m - α))) + 2 * m := by omega
            rw [this, Nat.add_mod_right]
          rw [heq]
          exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
        by_cases h12 : t₁ ≤ t₂
        · have hspan12 : i ≤ uc s₁ t₂ - uc s₁ t₁ := (harc_adj s₁ t₁ t₂ h12 ht₂).mp hadj
          have hmono0 : uc s₁ 0 ≤ uc s₁ t₁ := huc_mono s₁ 0 t₁ (Nat.zero_le _) (by omega)
          have hspan02 : i ≤ uc s₁ t₂ - uc s₁ 0 := by omega
          have hspan2m : uc s₁ (m - 1) - uc s₁ t₂ < i := by
            have hle := hspan_le s₁
            have hm2 := huc_mono s₁ t₂ (m - 1) (by omega) (by omega)
            omega
          have ht2_ge : m - α ≤ t₂ := by
            have hsh := huc_shift s₁ t₂ (m - 1 - t₂) (by omega)
            have hadd : t₂ + (m - 1 - t₂) = m - 1 := by omega
            rw [hadd] at hsh
            have hind := hIndep_of_span (pt s₁ t₂) (m - t₂) (by omega) (by omega) (by
              have : m - t₂ - 1 = m - 1 - t₂ := by omega
              rw [this, hsh]; exact hspan2m)
            have := hα_max (pt s₁ t₂) (m - t₂) (by omega) hind
            omega
          have ht1_lt : t₁ < m - α := by
            by_contra hge
            exact hs₀ (pt s₁ t₁) (hmem_α t₁ (by omega) ht₁) (pt s₁ t₂) (hmem_α t₂ ht2_ge ht₂) hadj
          apply Finset.mem_union_left
          rw [Finset.mem_product]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht1_lt),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨ht2_ge, ht₂⟩, (harc_adj s₁ 0 t₂ (Nat.zero_le _) ht₂).mpr hspan02⟩)⟩
        · have h21 : t₂ ≤ t₁ := by omega
          have hadj' : adj (pt s₁ t₂) (pt s₁ t₁) := (hadj_symm _ _).mp hadj
          have hspan21 : i ≤ uc s₁ t₁ - uc s₁ t₂ := (harc_adj s₁ t₂ t₁ h21 ht₁).mp hadj'
          have hmono0 : uc s₁ 0 ≤ uc s₁ t₂ := huc_mono s₁ 0 t₂ (Nat.zero_le _) (by omega)
          have hspan01 : i ≤ uc s₁ t₁ - uc s₁ 0 := by omega
          have hspan1m : uc s₁ (m - 1) - uc s₁ t₁ < i := by
            have hle := hspan_le s₁
            have hm1 := huc_mono s₁ t₁ (m - 1) (by omega) (by omega)
            omega
          have ht1_ge : m - α ≤ t₁ := by
            have hsh := huc_shift s₁ t₁ (m - 1 - t₁) (by omega)
            have hadd : t₁ + (m - 1 - t₁) = m - 1 := by omega
            rw [hadd] at hsh
            have hind := hIndep_of_span (pt s₁ t₁) (m - t₁) (by omega) (by omega) (by
              have : m - t₁ - 1 = m - 1 - t₁ := by omega
              rw [this, hsh]; exact hspan1m)
            have := hα_max (pt s₁ t₁) (m - t₁) (by omega) hind
            omega
          have ht2_lt : t₂ < m - α := by
            by_contra hge
            exact hs₀ (pt s₁ t₂) (hmem_α t₂ (by omega) ht₂) (pt s₁ t₁) (hmem_α t₁ ht1_ge ht₁) hadj'
          apply Finset.mem_union_right
          rw [Finset.mem_product]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨ht1_ge, ht₁⟩, (harc_adj s₁ 0 t₁ (Nat.zero_le _) ht₁).mpr hspan01⟩),
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht2_lt)⟩
      calc ((arc s₁ m ×ˢ arc s₁ m).filter (fun p => adj p.1 p.2)).card
          ≤ (((Finset.range (m - α)).image (pt s₁) ×ˢ R_idx.image (pt s₁)) ∪
             (R_idx.image (pt s₁) ×ˢ (Finset.range (m - α)).image (pt s₁))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (m - α)).image (pt s₁) ×ˢ R_idx.image (pt s₁)).card +
            (R_idx.image (pt s₁) ×ˢ (Finset.range (m - α)).image (pt s₁)).card := Finset.card_union_le _ _
        _ ≤ (m - α) * R_idx.card + R_idx.card * (m - α) := by
            simp only [Finset.card_product]
            have hrc : ((Finset.range (m - α)).image (pt s₁)).card ≤ m - α :=
              le_trans Finset.card_image_le (by rw [Finset.card_range])
            exact Nat.add_le_add (Nat.mul_le_mul hrc Finset.card_image_le)
              (Nat.mul_le_mul Finset.card_image_le hrc)
        _ = 2 * (R₀.card * (m - α)) := by rw [hRcard]; ring
    have hds := hdense s₁
    nlinarith [sq_nonneg ((R₀.card : ℤ) - 2 * ((m - α : ℕ) : ℤ))]
  have hdisj_LR : Disjoint L₀ R₀ := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rw [Finset.mem_filter, Finset.mem_range] at htL htR
    have h1 : i ≤ uc s₀ (m - 1) - uc s₀ t :=
      (harc_adj s₀ t (m - 1) (by omega) (by omega)).mp htL.2
    have h2 : uc s₀ (m + α) - uc s₀ t ≤ 2 * i - 1 := by
      have := (huc_adj s₀ t (m + α) (by omega) (by omega)).mp ((hadj_symm _ _).mp htR.2)
      exact this.2
    have hspan_mid : uc (pt s₀ (m - 1)) (α + 1) - uc (pt s₀ (m - 1)) 0 < i := by
      rw [huc_shift s₀ (m - 1) (α + 1) (by omega)]
      have hadd : m - 1 + (α + 1) = m + α := by omega
      rw [hadd]
      have hm1 := huc_mono s₀ t (m - 1) (by omega) (by omega)
      have hm2 := huc_mono s₀ (m - 1) (m + α) (by omega) (by omega)
      omega
    have hind := hIndep_of_span (pt s₀ (m - 1)) (α + 2) (by omega) (by omega) hspan_mid
    have := hα_max (pt s₀ (m - 1)) (α + 2) (by omega) hind
    omega
  have hcard_LR : L₀.card + R₀.card ≤ α := by
    rw [← Finset.card_union_of_disjoint hdisj_LR]
    calc (L₀ ∪ R₀).card ≤ (Finset.range α).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = α := Finset.card_range α
  omega

private lemma andrasfai_cyclic_sparse_half (i m : ℕ) (hi : 2 ≤ i) (hm : 1 ≤ m)
    (c : Fin (2 * m) → ℕ) (hc_lt : ∀ k, c k < 3 * i - 1) (hc_mono : Monotone c) :
    let K := 3 * i - 1
    let adj : Fin (2 * m) → Fin (2 * m) → Prop :=
      fun a b => i ≤ cdist K (c a) (c b) ∧ cdist K (c a) (c b) ≤ 2 * i - 1
    ∃ S : Finset (Fin (2 * m)), S.card = m ∧
      25 * ((S ×ˢ S).filter (fun p => adj p.1 p.2)).card ≤ 4 * m ^ 2 := by
  classical
  intro K adj
  let M := 2 * m
  have hMpos : 0 < M := by omega
  have hKpos : 0 < K := by omega
  let pt : Fin M → ℕ → Fin M := fun s t => ⟨(s.val + t) % M, Nat.mod_lt _ hMpos⟩
  have hpt_add : ∀ s t₁ t₂, pt (pt s t₁) t₂ = pt s (t₁ + t₂) := by
    intro s t₁ t₂
    ext
    simp only [pt, Nat.mod_add_mod, add_assoc]
  have hpt_zero : ∀ s, pt s 0 = s := by
    intro s; ext; simp only [pt, add_zero, Nat.mod_eq_of_lt s.isLt]
  have hpt_val_lt : ∀ s t, s.val + t < M → (pt s t).val = s.val + t := by
    intro s t h; exact Nat.mod_eq_of_lt h
  have hpt_val_ge : ∀ s t, M ≤ s.val + t → t < M → (pt s t).val = s.val + t - M := by
    intro s t h1 h2; exact mod_eq_sub_of_ge h1 (by omega)
  let uc : Fin M → ℕ → ℕ := fun s t =>
    if s.val + t < M then c (pt s t) else c (pt s t) + K
  have huc_zero : ∀ s, uc s 0 = c s := by
    intro s; simp only [uc, add_zero, s.isLt, ↓reduceIte, hpt_zero]
  have huc_mono : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < M → uc s t₁ ≤ uc s t₂ := by
    intro s t₁ t₂ h12 h2
    simp only [uc]
    by_cases h1 : s.val + t₁ < M
    · by_cases h2' : s.val + t₂ < M
      · simp only [h1, h2', ↓reduceIte]
        apply hc_mono
        change (pt s t₁).val ≤ (pt s t₂).val
        rw [hpt_val_lt s t₁ h1, hpt_val_lt s t₂ h2']; omega
      · simp only [h1, h2', ↓reduceIte]
        have := hc_lt (pt s t₁); omega
    · have h2' : ¬ (s.val + t₂ < M) := by omega
      simp only [h1, h2', ↓reduceIte]
      have hle : c (pt s t₁) ≤ c (pt s t₂) := by
        apply hc_mono
        change (pt s t₁).val ≤ (pt s t₂).val
        rw [hpt_val_ge s t₁ (by omega) (by omega), hpt_val_ge s t₂ (by omega) h2]; omega
      omega
  have huc_diff_le : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < M → uc s t₂ - uc s t₁ ≤ K := by
    intro s t₁ t₂ h12 h2
    simp only [uc]
    by_cases h1 : s.val + t₁ < M
    · by_cases h2' : s.val + t₂ < M
      · simp only [h1, h2', ↓reduceIte]
        have := hc_lt (pt s t₂); omega
      · simp only [h1, h2', ↓reduceIte]
        have hle : c (pt s t₂) ≤ c (pt s t₁) := by
          apply hc_mono
          change (pt s t₂).val ≤ (pt s t₁).val
          rw [hpt_val_ge s t₂ (by omega) h2, hpt_val_lt s t₁ h1]; omega
        omega
    · have h2' : ¬ (s.val + t₂ < M) := by omega
      simp only [h1, h2', ↓reduceIte]
      have := hc_lt (pt s t₂); omega
  have huc_shift : ∀ s t₁ t₂, t₁ + t₂ < M →
      uc (pt s t₁) t₂ - uc (pt s t₁) 0 = uc s (t₁ + t₂) - uc s t₁ := by
    intro s t₁ t₂ h12
    rw [huc_zero]
    simp only [uc, hpt_add]
    by_cases h1 : s.val + t₁ < M
    · have hv : (pt s t₁).val = s.val + t₁ := hpt_val_lt s t₁ h1
      by_cases h2 : s.val + (t₁ + t₂) < M
      · have hv2 : (pt s t₁).val + t₂ < M := by omega
        simp only [h1, h2, hv2, ↓reduceIte]
      · have hv2 : ¬ ((pt s t₁).val + t₂ < M) := by omega
        simp only [h1, h2, hv2, ↓reduceIte]
    · have hv : (pt s t₁).val = s.val + t₁ - M := hpt_val_ge s t₁ (by omega) (by omega)
      have hv2 : (pt s t₁).val + t₂ < M := by omega
      have h2 : ¬ (s.val + (t₁ + t₂) < M) := by omega
      simp only [h1, h2, hv2, ↓reduceIte]
      omega
  have huc_adj : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < M →
      (adj (pt s t₁) (pt s t₂) ↔ i ≤ uc s t₂ - uc s t₁ ∧ uc s t₂ - uc s t₁ ≤ 2 * i - 1) := by
    intro s t₁ t₂ h12 h2
    have hdiff_le := huc_diff_le s t₁ t₂ h12 h2
    have hmod : cdist K (c (pt s t₁)) (c (pt s t₂)) = (uc s t₂ - uc s t₁) % K := by
      unfold cdist
      simp only [uc]
      by_cases h1 : s.val + t₁ < M
      · by_cases h2' : s.val + t₂ < M
        · simp only [h1, h2', ↓reduceIte]
          have hle : c (pt s t₁) ≤ c (pt s t₂) := by
            apply hc_mono
            change (pt s t₁).val ≤ (pt s t₂).val
            rw [hpt_val_lt s t₁ h1, hpt_val_lt s t₂ h2']; omega
          have heq : c (pt s t₂) + K - c (pt s t₁) = (c (pt s t₂) - c (pt s t₁)) + K := by omega
          rw [heq, Nat.add_mod_right]
        · simp only [h1, h2', ↓reduceIte]
      · have h2' : ¬ (s.val + t₂ < M) := by omega
        simp only [h1, h2', ↓reduceIte]
        have hle : c (pt s t₁) ≤ c (pt s t₂) := by
          apply hc_mono
          change (pt s t₁).val ≤ (pt s t₂).val
          rw [hpt_val_ge s t₁ (by omega) (by omega), hpt_val_ge s t₂ (by omega) h2]; omega
        have heq1 : c (pt s t₂) + K - (c (pt s t₁) + K) = c (pt s t₂) - c (pt s t₁) := by omega
        have heq2 : c (pt s t₂) + K - c (pt s t₁) = (c (pt s t₂) - c (pt s t₁)) + K := by omega
        rw [heq1, heq2, Nat.add_mod_right]
    change (i ≤ cdist K (c (pt s t₁)) (c (pt s t₂)) ∧
      cdist K (c (pt s t₁)) (c (pt s t₂)) ≤ 2 * i - 1) ↔ _
    rw [hmod]
    by_cases hlt : uc s t₂ - uc s t₁ < K
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : uc s t₂ - uc s t₁ = K := by omega
      rw [heq, Nat.mod_self]
      omega
  have hadj_symm : ∀ a b, adj a b ↔ adj b a := by
    intro a b
    change (i ≤ cdist K (c a) (c b) ∧ cdist K (c a) (c b) ≤ 2 * i - 1) ↔
      (i ≤ cdist K (c b) (c a) ∧ cdist K (c b) (c a) ≤ 2 * i - 1)
    by_cases hab : c a = c b
    · simp only [hab, cdist, Nat.add_sub_cancel_left, Nat.mod_self]
    · have hsum := cdist_add_symm (hc_lt a) (hc_lt b) hab
      change (i ≤ cdist (3 * i - 1) (c a) (c b) ∧ cdist (3 * i - 1) (c a) (c b) ≤ 2 * i - 1) ↔
        (i ≤ cdist (3 * i - 1) (c b) (c a) ∧ cdist (3 * i - 1) (c b) (c a) ≤ 2 * i - 1)
      omega
  let arc : Fin M → ℕ → Finset (Fin M) := fun s len => (Finset.range len).image (pt s)
  have hpt_inj : ∀ s len, len ≤ M → Set.InjOn (pt s) (↑(Finset.range len) : Set ℕ) := by
    intro s len hlen t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hval : (pt s t₁).val = (pt s t₂).val := congrArg Fin.val heq
    by_cases h1 : s.val + t₁ < M <;> by_cases h2 : s.val + t₂ < M
    · rw [hpt_val_lt s t₁ h1, hpt_val_lt s t₂ h2] at hval; omega
    · rw [hpt_val_lt s t₁ h1, hpt_val_ge s t₂ (by omega) (by omega)] at hval; omega
    · rw [hpt_val_ge s t₁ (by omega) (by omega), hpt_val_lt s t₂ h2] at hval; omega
    · rw [hpt_val_ge s t₁ (by omega) (by omega), hpt_val_ge s t₂ (by omega) (by omega)] at hval; omega
  have harc_card : ∀ s len, len ≤ M → (arc s len).card = len := by
    intro s len hlen
    rw [Finset.card_image_of_injOn (hpt_inj s len hlen), Finset.card_range]
  let isIndepArc : Fin M → ℕ → Prop := fun s len =>
    ∀ x ∈ arc s len, ∀ y ∈ arc s len, ¬ adj x y
  have hIndep_of_span : ∀ s len, 1 ≤ len → len ≤ M → uc s (len - 1) - uc s 0 < i →
      isIndepArc s len := by
    intro s len hlen1 hlenM hspan x hx y hy
    simp only [arc, Finset.mem_image, Finset.mem_range] at hx hy
    obtain ⟨t₁, ht₁, rfl⟩ := hx
    obtain ⟨t₂, ht₂, rfl⟩ := hy
    by_cases h12 : t₁ ≤ t₂
    · rw [huc_adj s t₁ t₂ h12 (by omega)]
      have h1 := huc_mono s 0 t₁ (Nat.zero_le _) (by omega)
      have h2 := huc_mono s t₂ (len - 1) (by omega) (by omega)
      omega
    · rw [hadj_symm, huc_adj s t₂ t₁ (by omega) (by omega)]
      have h1 := huc_mono s 0 t₂ (Nat.zero_le _) (by omega)
      have h2 := huc_mono s t₁ (len - 1) (by omega) (by omega)
      omega
  let goodLens : Finset ℕ := (Finset.range (M + 1)).filter (fun len => ∃ s : Fin M, isIndepArc s len)
  have hgood_ne : goodLens.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [goodLens, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨0, hMpos⟩, hIndep_of_span ⟨0, hMpos⟩ 1 le_rfl (by omega) (by simp; omega)⟩
  let α := goodLens.max' hgood_ne
  have hα_mem : α ∈ goodLens := Finset.max'_mem goodLens hgood_ne
  have hα_ex : ∃ s : Fin M, isIndepArc s α := (Finset.mem_filter.mp hα_mem).2
  have hα_max : ∀ s : Fin M, ∀ len ≤ M, isIndepArc s len → len ≤ α := by
    intro s len hlen hind
    exact Finset.le_max' goodLens len (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), s, hind⟩)
  by_cases hαm : m ≤ α
  · obtain ⟨s₀, hs₀⟩ := hα_ex
    refine ⟨arc s₀ m, harc_card s₀ m (by omega), ?_⟩
    have hzero : ((arc s₀ m ×ˢ arc s₀ m).filter (fun p => adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.mem_product] at hp
      have hsub : arc s₀ m ⊆ arc s₀ α :=
        Finset.image_subset_image (Finset.range_mono hαm)
      exact hs₀ p.1 (hsub hp.1) p.2 (hsub hp.2)
    rw [hzero]; simp
  have hα_lt : α < m := by omega
  by_contra hcontra
  have hdense : ∀ s : Fin M, 4 * m ^ 2 < 25 * ((arc s m ×ˢ arc s m).filter (fun p => adj p.1 p.2)).card := by
    intro s
    exact lt_of_not_ge (fun h => hcontra ⟨arc s m, harc_card s m (by omega), h⟩)
  have hspan_ge : ∀ s : Fin M, i ≤ uc s (m - 1) - uc s 0 := by
    intro s
    by_contra hlt
    have := hα_max s m (by omega) (hIndep_of_span s m hm (by omega) (by omega))
    omega
  have hspan_le : ∀ s : Fin M, uc s (m - 1) - uc s 0 ≤ 2 * i - 1 := by
    intro s
    have hsh := huc_shift s m (m - 1) (by omega)
    have h1 := huc_mono s (m - 1) m (by omega) (by omega)
    have h2 := huc_diff_le s 0 (m + (m - 1)) (Nat.zero_le _) (by omega)
    have h3 := hspan_ge (pt s m)
    have h4 := huc_mono s 0 (m - 1) (Nat.zero_le _) (by omega)
    have h5 := huc_mono s m (m + (m - 1)) (by omega) (by omega)
    omega
  -- For any t1 <= t2 < m, adj (pt s t1) (pt s t2) <-> i <= uc s t2 - uc s t1
  have harc_adj : ∀ s t₁ t₂, t₁ ≤ t₂ → t₂ < m →
      (adj (pt s t₁) (pt s t₂) ↔ i ≤ uc s t₂ - uc s t₁) := by
    intro s t₁ t₂ h12 h2
    rw [huc_adj s t₁ t₂ h12 (by omega)]
    have h1 := huc_mono s 0 t₁ (Nat.zero_le _) (by omega)
    have h2' := huc_mono s t₂ (m - 1) (by omega) (by omega)
    have h3 := hspan_le s
    omega
  -- Case split: 5 * alpha < 4 * m vs 4 * m <= 5 * alpha
  by_cases hcase : 5 * α < 4 * m
  · -- Case 1: Proposition 3.1 (Claim 3.2 + cycle on Fin M)
    let fwd : Fin M → ℕ := fun x =>
      ((Finset.range M).filter (fun t => 1 ≤ t ∧ uc x t - uc x 0 < i)).card
    -- Neighbor count of x is <= alpha
    have hdeg_le_α : ∀ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card ≤ α := by
      intro x
      let T := (Finset.range M).filter (fun t => i ≤ uc x t - uc x 0 ∧ uc x t - uc x 0 ≤ 2 * i - 1)
      have hcard_eq : ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card = T.card := by
        refine Finset.card_bij (fun y _ => (y.val + M - x.val) % M) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy
          let t := (y.val + M - x.val) % M
          have htM : t < M := Nat.mod_lt _ hMpos
          have hpt_eq : pt x t = y := by
            ext
            simp only [pt, t, Nat.add_mod_mod]
            have : x.val + (y.val + M - x.val) = y.val + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
          have hadj_t : adj (pt x 0) (pt x t) := by rw [hpt_zero, hpt_eq]; exact hy.2
          rw [huc_adj x 0 t (Nat.zero_le _) htM] at hadj_t
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htM, hadj_t⟩
        · intro y₁ _ y₂ _ heq
          have h1 : pt x ((y₁.val + M - x.val) % M) = y₁ := by
            ext; simp only [pt, Nat.add_mod_mod]
            have : x.val + (y₁.val + M - x.val) = y₁.val + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y₁.isLt]
          have h2 : pt x ((y₂.val + M - x.val) % M) = y₂ := by
            ext; simp only [pt, Nat.add_mod_mod]
            have : x.val + (y₂.val + M - x.val) = y₂.val + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y₂.isLt]
          rw [← h1, ← h2, heq]
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          refine ⟨pt x t, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have := (huc_adj x 0 t (Nat.zero_le _) ht.1).mpr ht.2
            rwa [hpt_zero] at this
          · by_cases hlt : x.val + t < M
            · rw [hpt_val_lt x t hlt]
              have : x.val + t + M - x.val = t + M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht.1]
            · rw [hpt_val_ge x t (by omega) ht.1]
              have : x.val + t - M + M - x.val = t := by omega
              rw [this, Nat.mod_eq_of_lt ht.1]
      rw [hcard_eq]
      by_cases hT : T.Nonempty
      · let tmin := T.min' hT
        let tmax := T.max' hT
        have htmin_mem := Finset.min'_mem T hT
        have htmax_mem := Finset.max'_mem T hT
        rw [Finset.mem_filter, Finset.mem_range] at htmin_mem htmax_mem
        have hle_mm : tmin ≤ tmax := Finset.min'_le T tmax (Finset.max'_mem T hT)
        have hT_sub : T ⊆ Finset.Icc tmin tmax := fun t ht =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
        have hcard_le : T.card ≤ tmax - tmin + 1 := by
          calc T.card ≤ (Finset.Icc tmin tmax).card := Finset.card_le_card hT_sub
            _ = tmax + 1 - tmin := Nat.card_Icc tmin tmax
            _ = tmax - tmin + 1 := by omega
        have hsh := huc_shift x tmin (tmax - tmin) (by omega)
        have hadd : tmin + (tmax - tmin) = tmax := by omega
        rw [hadd] at hsh
        have hspan : uc (pt x tmin) (tmax - tmin) - uc (pt x tmin) 0 < i := by
          rw [hsh]
          have h1 : i ≤ uc x tmin - uc x 0 ∧ uc x tmin - uc x 0 ≤ 2 * i - 1 := htmin_mem.2
          have h2 : i ≤ uc x tmax - uc x 0 ∧ uc x tmax - uc x 0 ≤ 2 * i - 1 := htmax_mem.2
          have h3 := huc_mono x 0 tmin (Nat.zero_le _) htmin_mem.1
          have h4 := huc_mono x tmin tmax hle_mm htmax_mem.1
          omega
        have hind := hIndep_of_span (pt x tmin) (tmax - tmin + 1) (by omega) (by omega) (by simpa using hspan)
        exact le_trans hcard_le (hα_max (pt x tmin) (tmax - tmin + 1) (by omega) hind)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]; exact Nat.zero_le _
    -- Sum identity: sum_x (2 * fwd x + 1) + sum_x deg(x) = M^2
    have hsum_fwd : ∑ x : Fin M, (2 * fwd x + 1) +
        ∑ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card = M * M := by
      -- For every x != y, let t = (y - x) % M and t' = (x - y) % M; then d1 + d2 = K
      have hpair_sum : ∀ x y : Fin M, x ≠ y →
          (uc x ((y.val + M - x.val) % M) - uc x 0) +
          (uc y ((x.val + M - y.val) % M) - uc y 0) = K := by
        intro x y hne
        rw [huc_zero, huc_zero]
        by_cases hxy : x.val < y.val
        · have ht1 : (y.val + M - x.val) % M = y.val - x.val := by
            rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
          have ht2 : (x.val + M - y.val) % M = x.val + M - y.val :=
            Nat.mod_eq_of_lt (by omega)
          have h1 : x.val + (y.val - x.val) < M := by omega
          have h2 : ¬ (y.val + (x.val + M - y.val) < M) := by omega
          have hp1 : pt x (y.val - x.val) = y := by
            ext; rw [hpt_val_lt x _ h1]; omega
          have hp2 : pt y (x.val + M - y.val) = x := by
            ext; rw [hpt_val_ge y _ (by omega) (by omega)]; omega
          rw [ht1, ht2]
          simp only [uc, h1, h2, ↓reduceIte, hp1, hp2]
          have hcx : c x ≤ c y := hc_mono (Fin.le_def.mpr (le_of_lt hxy))
          have hcy := hc_lt y
          omega
        · have hyx : y.val < x.val := by omega
          have ht1 : (y.val + M - x.val) % M = y.val + M - x.val :=
            Nat.mod_eq_of_lt (by omega)
          have ht2 : (x.val + M - y.val) % M = x.val - y.val := by
            rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
          have h1 : ¬ (x.val + (y.val + M - x.val) < M) := by omega
          have h2 : y.val + (x.val - y.val) < M := by omega
          have hp1 : pt x (y.val + M - x.val) = y := by
            ext; rw [hpt_val_ge x _ (by omega) (by omega)]; omega
          have hp2 : pt y (x.val - y.val) = x := by
            ext; rw [hpt_val_lt y _ h2]; omega
          rw [ht1, ht2]
          simp only [uc, h1, h2, ↓reduceIte, hp1, hp2]
          have hcy : c y ≤ c x := hc_mono (Fin.le_def.mpr (le_of_lt hyx))
          have hcx := hc_lt x
          omega
      -- Rewrite fwd x as count over y : Fin M
      have hfwd_eq : ∀ x : Fin M, fwd x =
          ((Finset.univ : Finset (Fin M)).filter (fun y => x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i)).card := by
        intro x
        unfold fwd
        refine Finset.card_bij (fun t _ => pt x t) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          have hne : x ≠ pt x t := by
            intro heq
            have h1 := congrArg Fin.val heq
            by_cases hlt : x.val + t < M
            · rw [hpt_val_lt x t hlt] at h1; omega
            · rw [hpt_val_ge x t (by omega) ht.1] at h1; omega
          have hmod : ((pt x t).val + M - x.val) % M = t := by
            by_cases hlt : x.val + t < M
            · rw [hpt_val_lt x t hlt]
              have : x.val + t + M - x.val = t + M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht.1]
            · rw [hpt_val_ge x t (by omega) ht.1]
              have : x.val + t - M + M - x.val = t := by omega
              rw [this, Nat.mod_eq_of_lt ht.1]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hne, by rw [hmod]; exact ht.2.2⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
          exact hpt_inj x M le_rfl (Finset.mem_coe.mpr (Finset.mem_range.mpr ht₁.1))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr ht₂.1)) heq
        · intro y hy
          rw [Finset.mem_filter] at hy
          let t := (y.val + M - x.val) % M
          have htM : t < M := Nat.mod_lt _ hMpos
          have ht1 : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            have hpt0 : pt x t = y := by
              ext; simp only [pt, t, Nat.add_mod_mod]
              have : x.val + (y.val + M - x.val) = y.val + M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
            rw [ht0, hpt_zero] at hpt0
            exact hy.2.1 hpt0
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htM, ht1, hy.2.2⟩, ?_⟩
          ext; simp only [pt, t, Nat.add_mod_mod]
          have : x.val + (y.val + M - x.val) = y.val + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      -- Count ordered pairs (x, y) in Fin M x Fin M
      have htot : ∑ x : Fin M, ∑ y : Fin M,
          ((if x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i then 1 else 0) +
           (if y ≠ x ∧ uc y ((x.val + M - y.val) % M) - uc y 0 < i then 1 else 0) +
           (if adj x y then 1 else 0) +
           (if x = y then 1 else 0)) = M * M := by
        have h1 : ∀ x y : Fin M,
            (if x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i then 1 else 0) +
            (if y ≠ x ∧ uc y ((x.val + M - y.val) % M) - uc y 0 < i then 1 else 0) +
            (if adj x y then 1 else 0) +
            (if x = y then 1 else 0) = 1 := by
          intro x y
          by_cases hxy : x = y
          · subst hxy
            have hna : ¬ adj x x := by
              change ¬ (i ≤ cdist K (c x) (c x) ∧ cdist K (c x) (c x) ≤ 2 * i - 1)
              simp [cdist]; omega
            simp [hna]
          · have hps := hpair_sum x y hxy
            have hadj_iff : adj x y ↔
                i ≤ uc x ((y.val + M - x.val) % M) - uc x 0 ∧
                uc x ((y.val + M - x.val) % M) - uc x 0 ≤ 2 * i - 1 := by
              have hpt_eq : pt x ((y.val + M - x.val) % M) = y := by
                ext; simp only [pt, Nat.add_mod_mod]
                have : x.val + (y.val + M - x.val) = y.val + M := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
              have := huc_adj x 0 ((y.val + M - x.val) % M) (Nat.zero_le _) (Nat.mod_lt _ hMpos)
              rw [hpt_zero, hpt_eq] at this
              exact this
            have hne' : y ≠ x := Ne.symm hxy
            simp only [hxy, hne', ne_eq, not_false_eq_true, true_and, ↓reduceIte, hadj_iff]
            split_ifs <;> omega
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      -- Expand htot
      have hexp : ∑ x : Fin M, ∑ y : Fin M,
          ((if x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i then 1 else 0) +
           (if y ≠ x ∧ uc y ((x.val + M - y.val) % M) - uc y 0 < i then 1 else 0) +
           (if adj x y then 1 else 0) +
           (if x = y then 1 else 0)) =
          ∑ x : Fin M, (2 * fwd x + 1) +
          ∑ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card := by
        simp only [Finset.sum_add_distrib]
        have hswap : (∑ x : Fin M, ∑ y : Fin M,
            if y ≠ x ∧ uc y ((x.val + M - y.val) % M) - uc y 0 < i then 1 else 0) =
            ∑ x : Fin M, ∑ y : Fin M,
            if x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i then 1 else 0 := by
          rw [Finset.sum_comm]
        rw [hswap]
        have hf : (∑ x : Fin M, ∑ y : Fin M,
            if x ≠ y ∧ uc x ((y.val + M - x.val) % M) - uc x 0 < i then 1 else 0) =
            ∑ x : Fin M, fwd x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hfwd_eq x, Finset.card_filter]
        have ha : (∑ x : Fin M, ∑ y : Fin M, if adj x y then 1 else 0) =
            ∑ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
        have hd : (∑ x : Fin M, ∑ y : Fin M, if x = y then 1 else 0) = ∑ x : Fin M, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp
        rw [hf, ha, hd]
        conv_rhs => rw [← Finset.mul_sum]
        omega
      omega
    -- Hence sum_x (5 * (2 * fwd x + 1) - 6 * m) > 0 in Z
    have htotal_pos : (0 : ℤ) < ∑ x : Fin M, (5 * (2 * (fwd x : ℤ) + 1) - 6 * (m : ℤ)) := by
      have hdeg_sum : ∑ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card ≤ M * α := by
        calc ∑ x : Fin M, ((Finset.univ : Finset (Fin M)).filter (fun y => adj x y)).card
            ≤ ∑ _x : Fin M, α := Finset.sum_le_sum fun x _ => hdeg_le_α x
          _ = M * α := by simp [M]
      have hnat : 6 * m * M < 5 * ∑ x : Fin M, (2 * fwd x + 1) := by
        have h1 : M * M ≤ ∑ x : Fin M, (2 * fwd x + 1) + M * α := by omega
        have hMdef : M = 2 * m := rfl
        nlinarith
      have hsum_cast : ∑ x : Fin M, (5 * (2 * (fwd x : ℤ) + 1) - 6 * (m : ℤ)) =
          5 * (∑ x : Fin M, (2 * fwd x + 1) : ℕ) - 6 * (m : ℤ) * (M : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [← Finset.mul_sum, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        ring
      rw [hsum_cast]
      have hnatZ : (6 * m * M : ℤ) < (5 * ∑ x : Fin M, (2 * fwd x + 1) : ℤ) := by exact_mod_cast hnat
      linarith
    -- Now define V_s = {j < m | i <= uc s (m-1) - uc s j}, initial segment of length v_s >= 1
    let vlen : Fin M → ℕ := fun s =>
      ((Finset.range m).filter (fun j => i ≤ uc s (m - 1) - uc s j)).card
    have hvlen_mem : ∀ s j, j < m → (j < vlen s ↔ i ≤ uc s (m - 1) - uc s j) := by
      intro s j hj
      let P : ℕ → Prop := fun t => i ≤ uc s (m - 1) - uc s t
      have hanti : ∀ a b, a ≤ b → b < m → P b → P a := by
        intro a b hab hb hPb
        have := huc_mono s a b hab (by omega)
        have := huc_mono s b (m - 1) (by omega) (by omega)
        omega
      have hfilter_eq : (Finset.range m).filter P = Finset.range (vlen s) := by
        have hle_v : vlen s ≤ m := by
          calc vlen s ≤ (Finset.range m).card := Finset.card_filter_le _ _
            _ = m := Finset.card_range m
        -- Every element of filter is < vlen s? Prove by showing if k not in filter then all >= k not in filter
        by_cases hfull : ∀ t < m, P t
        · have hf : (Finset.range m).filter P = Finset.range m :=
            Finset.filter_true_of_mem fun t ht => hfull t (Finset.mem_range.mp ht)
          have hv : vlen s = m := by change ((Finset.range m).filter P).card = m; rw [hf, Finset.card_range]
          rw [hf, hv]
        · have hex : ∃ t < m, ¬ P t := by
            by_contra h; exact hfull fun t ht => by by_contra hp; exact h ⟨t, ht, hp⟩
          let k := Nat.find hex
          have hk_lt : k < m := (Nat.find_spec hex).1
          have hk_not : ¬ P k := (Nat.find_spec hex).2
          have hf : (Finset.range m).filter P = Finset.range k := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨htm, hPt⟩
              by_contra hge
              exact hk_not (hanti k t (by omega) htm hPt)
            · intro htk
              refine ⟨by omega, ?_⟩
              by_contra hnp
              exact Nat.find_min hex htk ⟨by omega, hnp⟩
          have hv : vlen s = k := by change ((Finset.range m).filter P).card = k; rw [hf, Finset.card_range]
          rw [hf, hv]
      have := Finset.ext_iff.mp hfilter_eq j
      simp only [Finset.mem_filter, Finset.mem_range, hj, true_and] at this
      exact this.symm
    have hvlen_pos : ∀ s, 1 ≤ vlen s := by
      intro s
      have := (hvlen_mem s 0 hm).mpr (hspan_ge s)
      omega
    have hvlen_le : ∀ s, vlen s ≤ m := by
      intro s
      calc vlen s ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    -- Claim 3.2: for every s, sum_{j < vlen s} (5 * (2 * fwd (pt s j) + 1) - 6 * m) < 0
    have hclaim : ∀ s : Fin M,
        ∑ j ∈ Finset.range (vlen s), (5 * (2 * (fwd (pt s j) : ℤ) + 1) - 6 * (m : ℤ)) < 0 := by
      intro s
      -- Count directed edges in arc s m: 2 * (num pairs j < t < m with adj (pt s j) (pt s t))
      have hedge_eq : ((arc s m ×ˢ arc s m).filter (fun p => adj p.1 p.2)).card =
          2 * ∑ j ∈ Finset.range (vlen s), (m - 1 - j - fwd (pt s j)) := by
        -- First relate to ordered pairs (t1, t2) in range m x range m
        have h1 : ((arc s m ×ˢ arc s m).filter (fun p => adj p.1 p.2)).card =
            ((Finset.range m ×ˢ Finset.range m).filter (fun p => adj (pt s p.1) (pt s p.2))).card := by
          refine Finset.card_bij (fun p _ =>
            (((p.1.val + M - s.val) % M), ((p.2.val + M - s.val) % M))) ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            simp only [arc, Finset.mem_image, Finset.mem_range] at hp
            obtain ⟨⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩, hadj⟩ := hp
            have hm1 : ((pt s t₁).val + M - s.val) % M = t₁ := by
              by_cases hlt : s.val + t₁ < M
              · rw [hpt_val_lt s t₁ hlt]; have : s.val + t₁ + M - s.val = t₁ + M := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [hpt_val_ge s t₁ (by omega) (by omega)]; have : s.val + t₁ - M + M - s.val = t₁ := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
            have hm2 : ((pt s t₂).val + M - s.val) % M = t₂ := by
              by_cases hlt : s.val + t₂ < M
              · rw [hpt_val_lt s t₂ hlt]; have : s.val + t₂ + M - s.val = t₂ + M := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [hpt_val_ge s t₂ (by omega) (by omega)]; have : s.val + t₂ - M + M - s.val = t₂ := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hm2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht₁, Finset.mem_range.mpr ht₂⟩, hadj⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
            have hinv : ∀ x ∈ arc s m, pt s ((x.val + M - s.val) % M) = x := by
              intro x _
              ext; simp only [pt, Nat.add_mod_mod]
              have : s.val + (x.val + M - s.val) = x.val + M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
            have h1' : (p₁.1.val + M - s.val) % M = (p₂.1.val + M - s.val) % M := congrArg Prod.fst heq
            have h2' : (p₁.2.val + M - s.val) % M = (p₂.2.val + M - s.val) % M := congrArg Prod.snd heq
            exact Prod.ext
              (by rw [← hinv p₁.1 hp₁.1.1, ← hinv p₂.1 hp₂.1.1, h1'])
              (by rw [← hinv p₁.2 hp₁.1.2, ← hinv p₂.2 hp₂.1.2, h2'])
          · intro q hq
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
            refine ⟨(pt s q.1, pt s q.2), ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq.1.1),
                 Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq.1.2)⟩, hq.2⟩
            · have hMdef : M = 2 * m := rfl
              apply Prod.ext
              · dsimp only
                by_cases hlt : s.val + q.1 < M
                · rw [hpt_val_lt s q.1 hlt]; have : s.val + q.1 + M - s.val = q.1 + M := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [hpt_val_ge s q.1 (by omega) (by omega)]; have : s.val + q.1 - M + M - s.val = q.1 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
              · dsimp only
                by_cases hlt : s.val + q.2 < M
                · rw [hpt_val_lt s q.2 hlt]; have : s.val + q.2 + M - s.val = q.2 + M := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · rw [hpt_val_ge s q.2 (by omega) (by omega)]; have : s.val + q.2 - M + M - s.val = q.2 := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        -- Split into p.1 < p.2 and p.2 < p.1
        have hsplit : ((Finset.range m ×ˢ Finset.range m).filter (fun p => adj (pt s p.1) (pt s p.2))).card =
            2 * ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2 ∧ adj (pt s p.1) (pt s p.2))).card := by
          let A := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2 ∧ adj (pt s p.1) (pt s p.2))
          let B := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.2 < p.1 ∧ adj (pt s p.1) (pt s p.2))
          have hunion : (Finset.range m ×ˢ Finset.range m).filter (fun p => adj (pt s p.1) (pt s p.2)) = A ∪ B := by
            ext p
            simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ⟨hp, hadj⟩
              have hne : p.1 ≠ p.2 := by
                intro heq; rw [heq] at hadj
                change i ≤ cdist K (c (pt s p.2)) (c (pt s p.2)) ∧ _ at hadj
                simp [cdist] at hadj; omega
              rcases lt_or_gt_of_ne hne with h | h
              · exact Or.inl ⟨hp, h, hadj⟩
              · exact Or.inr ⟨hp, h, hadj⟩
            · rintro (⟨hp, _, hadj⟩ | ⟨hp, _, hadj⟩) <;> exact ⟨hp, hadj⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro p hA hB
            simp only [A, B, Finset.mem_filter] at hA hB
            omega
          have hAB : B.card = A.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, (hadj_symm _ _).mp hp.2.2⟩
            · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
            · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, (hadj_symm _ _).mp hp.2.2⟩, rfl⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj, hAB]; ring
        rw [hsplit]
        congr 1
        rw [Finset.card_filter, Finset.sum_product]
        have hzero_ge : ∀ j ∈ Finset.range m, vlen s ≤ j →
            ∑ t ∈ Finset.range m, (if j < t ∧ adj (pt s j) (pt s t) then 1 else 0) = 0 := by
          intro j hj hge
          rw [Finset.mem_range] at hj
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_range] at ht
          rw [ite_eq_right_iff]
          rintro ⟨hjt, hadj⟩
          exfalso
          rw [harc_adj s j t (le_of_lt hjt) ht] at hadj
          have hmono := huc_mono s t (m - 1) (by omega) (by omega)
          have hlt := (hvlen_mem s j hj).mpr (by omega)
          omega
        rw [← Finset.sum_subset (Finset.range_mono (hvlen_le s)) (fun j hj hnot =>
          hzero_ge j hj (by rw [Finset.mem_range] at hnot; omega))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hjm : j < m := lt_of_lt_of_le hj (hvlen_le s)
        have hj_span : i ≤ uc s (m - 1) - uc s j := (hvlen_mem s j hjm).mp hj
        -- For this j, fwd (pt s j) = card{d in [1, m-1-j] | uc s (j+d) - uc s j < i}
        have hfwd_j : fwd (pt s j) =
            ((Finset.range (m - 1 - j)).filter (fun d => uc s (j + (d + 1)) - uc s j < i)).card := by
          unfold fwd
          refine Finset.card_bij (fun t _ => t - 1) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_filter, Finset.mem_range] at ht
            have ht_lt : t < m - 1 - j + 1 := by
              by_contra hge
              have hsh := huc_shift s j (m - 1 - j) (by omega)
              have hadd : j + (m - 1 - j) = m - 1 := by omega
              rw [hadd] at hsh
              have hmono := huc_mono (pt s j) (m - 1 - j) t (by omega) ht.1
              omega
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            have hsh := huc_shift s j t (by omega)
            have heq : t - 1 + 1 = t := by omega
            rw [heq, ← hsh]
            exact ht.2.2
          · intro t₁ ht₁ t₂ ht₂ heq
            rw [Finset.mem_filter] at ht₁ ht₂
            omega
          · intro d hd
            rw [Finset.mem_filter, Finset.mem_range] at hd
            refine ⟨d + 1, ?_, by omega⟩
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, ?_⟩
            rw [huc_shift s j (d + 1) (by omega)]
            exact hd.2
        -- And card{t in range m | j < t / adj (pt s j) (pt s t)} = (m - 1 - j) - fwd (pt s j)
        have hcnt_j : (∑ t ∈ Finset.range m, if j < t ∧ adj (pt s j) (pt s t) then 1 else 0) =
            ((Finset.range (m - 1 - j)).filter (fun d => ¬ (uc s (j + (d + 1)) - uc s j < i))).card := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun t _ => t - j - 1) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_filter, Finset.mem_range] at ht
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            have heq : j + (t - j - 1 + 1) = t := by omega
            rw [heq]
            have := (harc_adj s j t (le_of_lt ht.2.1) ht.1).mp ht.2.2
            omega
          · intro t₁ ht₁ t₂ ht₂ heq
            rw [Finset.mem_filter] at ht₁ ht₂
            omega
          · intro d hd
            rw [Finset.mem_filter, Finset.mem_range] at hd
            refine ⟨j + (d + 1), ?_, by omega⟩
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, ?_⟩
            rw [harc_adj s j (j + (d + 1)) (by omega) (by omega)]
            omega
        rw [hcnt_j, hfwd_j]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := Finset.range (m - 1 - j)) (p := fun d => uc s (j + (d + 1)) - uc s j < i)
        rw [Finset.card_range] at hcomp
        omega
      -- Now plug into hdense s and do Claim 3.2 algebra!
      have hds := hdense s
      rw [hedge_eq] at hds
      -- Note fwd (pt s j) <= m - 1 - j for each j < vlen s
      have hfwd_le : ∀ j ∈ Finset.range (vlen s), fwd (pt s j) ≤ m - 1 - j := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j < m := lt_of_lt_of_le hj (hvlen_le s)
        have hj_span : i ≤ uc s (m - 1) - uc s j := (hvlen_mem s j hjm).mp hj
        unfold fwd
        have hsub : (Finset.range M).filter (fun t => 1 ≤ t ∧ uc (pt s j) t - uc (pt s j) 0 < i) ⊆
            Finset.Icc 1 (m - 1 - j) := by
          intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_Icc]
          refine ⟨ht.2.1, ?_⟩
          by_contra hgt
          have hsh := huc_shift s j (m - 1 - j) (by omega)
          have hadd : j + (m - 1 - j) = m - 1 := by omega
          rw [hadd] at hsh
          have hmono := huc_mono (pt s j) (m - 1 - j) t (by omega) ht.1
          omega
        calc ((Finset.range M).filter _).card ≤ (Finset.Icc 1 (m - 1 - j)).card := Finset.card_le_card hsub
          _ = m - 1 - j := by rw [Nat.card_Icc]; omega
      -- Sum in Z: 2 * sum_{j < v} (m - 1 - j - fwd(pt s j)) = 2*m*v - v^2 - sum_{j < v} (2*fwd + 1)
      have hsum_id : (2 * ∑ j ∈ Finset.range (vlen s), (m - 1 - j - fwd (pt s j)) : ℤ) =
          2 * (m : ℤ) * (vlen s : ℤ) - (vlen s : ℤ) ^ 2 -
          ∑ j ∈ Finset.range (vlen s), (2 * (fwd (pt s j) : ℤ) + 1) := by
        have htri : (∑ j ∈ Finset.range (vlen s), (2 * (m : ℤ) - 2 * (j : ℤ) - 1)) =
            2 * (m : ℤ) * (vlen s : ℤ) - (vlen s : ℤ) ^ 2 := by
          induction (vlen s) with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        have hstep : (2 * ∑ j ∈ Finset.range (vlen s), (m - 1 - j - fwd (pt s j)) : ℤ) =
            ∑ j ∈ Finset.range (vlen s), ((2 * (m : ℤ) - 2 * (j : ℤ) - 1) - (2 * (fwd (pt s j) : ℤ) + 1)) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hf := hfwd_le j hj
          have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) (hvlen_le s)
          omega
        rw [hstep, Finset.sum_sub_distrib, htri]
      have hdsZ : (4 * (m : ℤ) ^ 2) < 25 * (2 * ∑ j ∈ Finset.range (vlen s), (m - 1 - j - fwd (pt s j)) : ℤ) := by
        exact_mod_cast hds
      rw [hsum_id] at hdsZ
      have hrearr : ∑ j ∈ Finset.range (vlen s), (5 * (2 * (fwd (pt s j) : ℤ) + 1) - 6 * (m : ℤ)) =
          5 * (∑ j ∈ Finset.range (vlen s), (2 * (fwd (pt s j) : ℤ) + 1)) - 6 * (m : ℤ) * (vlen s : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
        simp only [← Finset.mul_sum]
        ring
      rw [hrearr]
      nlinarith [sq_nonneg (5 * (vlen s : ℤ) - 2 * (m : ℤ))]
    -- Follow s_{k+1} = pt s_k (vlen s_k) to get a cycle on Fin M!
    let nextS : Fin M → Fin M := fun s => pt s (vlen s)
    let seq : ℕ → Fin M := fun k => nextS^[k] ⟨0, hMpos⟩
    have hrep : ∃ p q, p < q ∧ seq p = seq q := by
      -- Use pigeonhole on Fin (M + 1)
      have hpig : ∃ a b : Fin (M + 1), a ≠ b ∧ seq a.val = seq b.val := by
        by_contra h
        have hinj : Function.Injective (fun a : Fin (M + 1) => seq a.val) := by
          intro a b hab
          by_contra hne
          exact h ⟨a, b, hne, hab⟩
        have hle := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨a, b, hne, hab⟩ := hpig
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨a.val, b.val, hlt, hab⟩
      · exact ⟨b.val, a.val, hgt, hab.symm⟩
    obtain ⟨p, q, hpq, hseq_eq⟩ := hrep
    -- Track total steps L = sum_{k in [p, q)} vlen (seq k)
    let L := ∑ k ∈ Finset.Ico p q, vlen (seq k)
    have hL_pos : 0 < L := by
      have hmem : p ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩
      have h1 := hvlen_pos (seq p)
      have h2 := Finset.single_le_sum (f := fun k => vlen (seq k)) (fun _ _ => Nat.zero_le _) hmem
      omega
    -- By induction on d, seq (p + d) = pt (seq p) (sum_{k in [p, p+d)} vlen (seq k))
    have hseq_pt : ∀ d, seq (p + d) = pt (seq p) (∑ k ∈ Finset.Ico p (p + d), vlen (seq k)) := by
      intro d
      induction d with
      | zero => simp [hpt_zero]
      | succ d ih =>
        have hstep : seq (p + (d + 1)) = pt (seq (p + d)) (vlen (seq (p + d))) := by
          rw [← Nat.add_assoc]
          change nextS^[p + d + 1] ⟨0, hMpos⟩ = pt (nextS^[p + d] ⟨0, hMpos⟩) _
          rw [Function.iterate_succ_apply']
        rw [hstep, show p + (d + 1) = (p + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ← hpt_add, ih]
    have hpt_L : pt (seq p) L = seq p := by
      have h1 := hseq_pt (q - p)
      have hadd : p + (q - p) = q := by omega
      rw [hadd] at h1
      rw [← h1, hseq_eq]
    have hM_dvd_L : M ∣ L := by
      have hv : ((seq p).val + L) % M = (seq p).val := congrArg Fin.val hpt_L
      have h2 : L % M = 0 := by
        have hmod := Nat.add_mod (seq p).val L M
        have hlt := (seq p).isLt
        have hlm := Nat.mod_lt L hMpos
        rw [Nat.mod_eq_of_lt hlt, hv] at hmod
        by_cases hsum : (seq p).val + L % M < M
        · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
        · rw [mod_eq_sub_of_ge (by omega) (by omega)] at hmod; omega
      exact Nat.dvd_of_mod_eq_zero h2
    obtain ⟨w, hw⟩ := hM_dvd_L
    have hw_pos : 1 ≤ w := by
      by_contra h0
      have hw0 : w = 0 := by omega
      have hL0 : L = 0 := by rw [hw, hw0, mul_zero]
      omega
    -- Sum of weight g(x) = 5*(2*fwd x + 1) - 6*m along the cycle is BOTH < 0 and = w * total > 0!
    let g : Fin M → ℤ := fun x => 5 * (2 * (fwd x : ℤ) + 1) - 6 * (m : ℤ)
    have hcycle_neg : ∑ k ∈ Finset.Ico p q, ∑ j ∈ Finset.range (vlen (seq k)), g (pt (seq k) j) < 0 := by
      refine Finset.sum_neg (fun k _ => hclaim (seq k)) ?_
      exact ⟨p, Finset.mem_Ico.mpr ⟨le_rfl, hpq⟩⟩
    -- Flatten the double sum into sum_{t < L} g (pt (seq p) t)
    have hflat : ∀ d, ∑ k ∈ Finset.Ico p (p + d), ∑ j ∈ Finset.range (vlen (seq k)), g (pt (seq k) j) =
        ∑ t ∈ Finset.range (∑ k ∈ Finset.Ico p (p + d), vlen (seq k)), g (pt (seq p) t) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show p + (d + 1) = (p + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hseq_pt d, hpt_add]
    have hflat_L : ∑ k ∈ Finset.Ico p q, ∑ j ∈ Finset.range (vlen (seq k)), g (pt (seq k) j) =
        ∑ t ∈ Finset.range (M * w), g (pt (seq p) t) := by
      have := hflat (q - p)
      have hadd : p + (q - p) = q := by omega
      rw [hadd] at this
      rw [this, show (∑ k ∈ Finset.Ico p q, vlen (seq k)) = L from rfl, hw]
    -- And sum_{t < M * w} g (pt (seq p) t) = w * sum_{x : Fin M} g x
    have hwrap : ∀ r : ℕ, ∑ t ∈ Finset.range (M * r), g (pt (seq p) t) =
        (r : ℤ) * ∑ x : Fin M, g x := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have hblock : ∑ j ∈ Finset.range M, g (pt (seq p) (M * r + j)) = ∑ x : Fin M, g x := by
          have hper : ∀ j, pt (seq p) (M * r + j) = pt (seq p) j := by
            intro j; ext; simp only [pt]
            have : (seq p).val + (M * r + j) = ((seq p).val + j) + M * r := by ring
            rw [this, Nat.add_mul_mod_self_left]
          simp only [hper]
          refine Finset.sum_bij (fun j _ => pt (seq p) j) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ heq
            exact hpt_inj (seq p) M le_rfl (Finset.mem_coe.mpr hj₁) (Finset.mem_coe.mpr hj₂) heq
          · intro x _
            refine ⟨(x.val + M - (seq p).val) % M, Finset.mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩
            ext; simp only [pt, Nat.add_mod_mod]
            have : (seq p).val + (x.val + M - (seq p).val) = x.val + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          · intro _ _; rfl
        rw [hblock]; push_cast; ring
    rw [hflat_L, hwrap w] at hcycle_neg
    have hpos_w : (0 : ℤ) < (w : ℤ) * ∑ x : Fin M, g x := mul_pos (by exact_mod_cast hw_pos) htotal_pos
    linarith
  · obtain ⟨s₀, hs₀⟩ := hα_ex
    exact andrasfai_case2 i m α hi hm hα_lt (by omega) hMpos pt
      (fun _ _ => rfl) hpt_zero uc huc_mono huc_shift adj hadj_symm huc_adj harc_adj
      hspan_le hIndep_of_span hα_max s₀ hs₀ (fun s => by convert hdense s)

private def gammaIdx {i : ℕ} : VegaVertex i → ℕ
  | .red j => j.val
  | .blue k => i + k.val
  | .green l => 2 * i + l.val
  | _ => 0

private lemma gammaIdx_lt {i : ℕ} (hi : 2 ≤ i) (v : VegaVertex i) :
    gammaIdx v < 3 * i - 1 := by
  cases v with
  | red j => simp only [gammaIdx]; omega
  | blue k => simp only [gammaIdx]; omega
  | green l => simp only [gammaIdx]; omega
  | _ => simp only [gammaIdx]; omega

private lemma vegaForward_gamma_iff {i : ℕ} (hi : 2 ≤ i) (u v : VegaVertex i)
    (hu : (∃ j, u = .red j) ∨ (∃ k, u = .blue k) ∨ (∃ l, u = .green l))
    (hv : (∃ j, v = .red j) ∨ (∃ k, v = .blue k) ∨ (∃ l, v = .green l)) :
    (VegaForward u v ∨ VegaForward v u) ↔
      i ≤ cdist (3 * i - 1) (gammaIdx u) (gammaIdx v) ∧
      cdist (3 * i - 1) (gammaIdx u) (gammaIdx v) ≤ 2 * i - 1 := by
  have hcd : ∀ a b : ℕ, a < 3 * i - 1 → b < 3 * i - 1 →
      cdist (3 * i - 1) a b = if a ≤ b then b - a else b + (3 * i - 1) - a := by
    intro a b ha hb
    unfold cdist
    split_ifs with h
    · rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
    · exact Nat.mod_eq_of_lt (by omega)
  rcases hu with ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩ <;>
  rcases hv with ⟨j', rfl⟩ | ⟨k', rfl⟩ | ⟨l', rfl⟩
  · have := j.isLt; have := j'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> exact ⟨False.elim, fun h => by omega⟩
  · have := j.isLt; have := k'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := j.isLt; have := l'.isLt; simp only [VegaForward, gammaIdx, false_or]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := k.isLt; have := j'.isLt; simp only [VegaForward, gammaIdx, false_or]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := k.isLt; have := k'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> exact ⟨False.elim, fun h => by omega⟩
  · have := k.isLt; have := l'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := l.isLt; have := j'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := l.isLt; have := k'.isLt; simp only [VegaForward, gammaIdx, false_or]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> constructor <;> intro h <;> omega
  · have := l.isLt; have := l'.isLt; simp only [VegaForward, gammaIdx, or_false]; rw [hcd _ _ (by omega) (by omega)]; split_ifs <;> exact ⟨False.elim, fun h => by omega⟩

private lemma andrasfai_sparse_half {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (W : Finset (Fin n))
    (hW_gamma : ∀ u ∈ W, (∃ j, f u = .red j) ∨ (∃ k, f u = .blue k) ∨ (∃ l, f u = .green l))
    (m : ℕ) (hW_card : W.card = 2 * m) :
    ∃ Q ⊆ W, Q.card = m ∧ 25 * dirEdges G Q ≤ 4 * m ^ 2 := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [dirEdges]⟩
  have hm : 1 ≤ m := by omega
  let L : List (Fin n) := W.toList.mergeSort (fun u v => decide (gammaIdx (f u) ≤ gammaIdx (f v)))
  have hL_perm : L.Perm W.toList := List.mergeSort_perm W.toList _
  have hL_len : L.length = 2 * m := by
    rw [hL_perm.length_eq, Finset.length_toList, hW_card]
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList W)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ W := fun x => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun u v => decide (gammaIdx (f u) ≤ gammaIdx (f v)) = true) :=
    List.pairwise_mergeSort (le := fun u v => decide (gammaIdx (f u) ≤ gammaIdx (f v)))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by by_cases h : gammaIdx (f a) ≤ gammaIdx (f b) <;> simp [h]; omega) W.toList
  let e : Fin (2 * m) → Fin n := fun k => L.get ⟨k.val, by rw [hL_len]; exact k.isLt⟩
  have he_inj : Function.Injective e := by
    intro a b hab
    have h1 : (⟨a.val, by rw [hL_len]; exact a.isLt⟩ : Fin L.length) =
              ⟨b.val, by rw [hL_len]; exact b.isLt⟩ :=
      (List.nodup_iff_injective_get.mp hL_nodup) hab
    exact Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin L.length → ℕ) h1)
  have he_mem : ∀ k, e k ∈ W := fun k => (hL_mem _).mp (List.get_mem L _)
  let c : Fin (2 * m) → ℕ := fun k => gammaIdx (f (e k))
  have hc_lt : ∀ k, c k < 3 * i - 1 := fun k => gammaIdx_lt hi (f (e k))
  have hc_mono : Monotone c := by
    intro a b hab
    by_cases heq : a = b
    · rw [heq]
    · have hlt : a.val < b.val := lt_of_le_of_ne hab (Fin.val_ne_of_ne heq)
      have hp := List.pairwise_iff_get.mp hL_sorted ⟨a.val, by rw [hL_len]; exact a.isLt⟩
        ⟨b.val, by rw [hL_len]; exact b.isLt⟩ hlt
      exact of_decide_eq_true hp
  obtain ⟨S, hScard, hSedge⟩ := andrasfai_cyclic_sparse_half i m hi hm c hc_lt hc_mono
  refine ⟨S.image e, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact he_mem k
  · rw [Finset.card_image_of_injective S he_inj, hScard]
  · have hedge_eq : dirEdges G (S.image e) =
        ((S ×ˢ S).filter (fun p =>
          i ≤ cdist (3 * i - 1) (c p.1) (c p.2) ∧ cdist (3 * i - 1) (c p.1) (c p.2) ≤ 2 * i - 1)).card := by
      unfold dirEdges
      refine Finset.card_bij (fun p _ =>
        (Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).1),
         Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).2)))
        ?_ ?_ ?_
      · intro p hp
        let a := Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        let ha := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        let b := Classical.choose (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
        let hb := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha.1, hb.1⟩, ?_⟩
        have hadj : G.Adj (e a) (e b) := by
          rw [ha.2, hb.2]; exact (Finset.mem_filter.mp hp).2
        rw [hblow.2.2] at hadj
        exact (vegaForward_gamma_iff hi _ _ (hW_gamma _ (he_mem a)) (hW_gamma _ (he_mem b))).mp hadj.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have ha1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1)).2
        have hb1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2)).2
        have ha2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1)).2
        have hb2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2)).2
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        exact Prod.ext (by rw [← ha1, ← ha2, h1]) (by rw [← hb1, ← hb2, h2])
      · rintro ⟨a, b⟩ hab
        rw [Finset.mem_filter, Finset.mem_product] at hab
        have hadj : G.Adj (e a) (e b) := by
          rw [hblow.2.2]
          refine ⟨hblow.1 _, hblow.1 _, ?_⟩
          exact (vegaForward_gamma_iff hi _ _ (hW_gamma _ (he_mem a)) (hW_gamma _ (he_mem b))).mpr hab.2
        have hmem : (e a, e b) ∈ ((S.image e ×ˢ S.image e).filter (fun p => G.Adj p.1 p.2)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem e hab.1.1, Finset.mem_image_of_mem e hab.1.2⟩, hadj⟩
        refine ⟨(e a, e b), hmem, ?_⟩
        apply Prod.ext
        · exact he_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1)).2
        · exact he_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2)).2
    rw [hedge_eq]
    exact hSedge

-- Stage 3: Bipartite edge bound helper + Proposition 4.4

private lemma dirEdges_union_isolated {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n))
    (hA : ∀ u ∈ A, ∀ v ∈ A ∪ B, ¬ G.Adj u v) :
    dirEdges G (A ∪ B) = dirEdges G B := by
  unfold dirEdges
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
  constructor
  · rintro ⟨⟨hu, hv⟩, hadj⟩
    refine ⟨⟨?_, ?_⟩, hadj⟩
    · rcases hu with hu | hu
      · exact absurd hadj (hA u hu v (by simp [hv]))
      · exact hu
    · rcases hv with hv | hv
      · exact absurd hadj.symm (hA v hv u (by simp [hu]))
      · exact hv
  · rintro ⟨⟨hu, hv⟩, hadj⟩
    exact ⟨⟨Or.inr hu, Or.inr hv⟩, hadj⟩

private lemma dirEdges_two_bip {n : ℕ} (G : SimpleGraph (Fin n))
    (F X1 Y1 X2 Y2 : Finset (Fin n))
    (hcov : ∀ u ∈ F, ∀ v ∈ F, G.Adj u v →
      (u ∈ X1 ∧ v ∈ Y1) ∨ (u ∈ Y1 ∧ v ∈ X1) ∨
      (u ∈ X2 ∧ v ∈ Y2) ∨ (u ∈ Y2 ∧ v ∈ X2)) :
    dirEdges G F ≤ 2 * (X1.card * Y1.card + X2.card * Y2.card) := by
  unfold dirEdges
  have hsub : (F ×ˢ F).filter (fun p => G.Adj p.1 p.2) ⊆
      ((X1 ×ˢ Y1) ∪ (Y1 ×ˢ X1)) ∪ ((X2 ×ˢ Y2) ∪ (Y2 ×ˢ X2)) := by
    rintro ⟨u, v⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hcov u hp.1.1 v hp.1.2 hp.2 with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr h))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr h))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_product.mpr h))
  calc ((F ×ˢ F).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (((X1 ×ˢ Y1) ∪ (Y1 ×ˢ X1)) ∪ ((X2 ×ˢ Y2) ∪ (Y2 ×ˢ X2))).card := Finset.card_le_card hsub
    _ ≤ ((X1 ×ˢ Y1) ∪ (Y1 ×ˢ X1)).card + ((X2 ×ˢ Y2) ∪ (Y2 ×ˢ X2)).card := Finset.card_union_le _ _
    _ ≤ ((X1 ×ˢ Y1).card + (Y1 ×ˢ X1).card) + ((X2 ×ˢ Y2).card + (Y2 ×ˢ X2).card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ = 2 * (X1.card * Y1.card + X2.card * Y2.card) := by simp only [Finset.card_product]; ring

private lemma two_bip_ordered_bound (a b c d : ℕ) (h1 : c ≤ a) (h2 : b ≤ d) :
    8 * (a * b + c * d) ≤ (a + b + c + d) ^ 2 := by
  have hprod : (0 : ℤ) ≤ ((a : ℤ) - (c : ℤ)) * ((d : ℤ) - (b : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have hsq : (0 : ℤ) ≤ (((a : ℤ) + (c : ℤ)) - ((b : ℤ) + (d : ℤ))) ^ 2 := sq_nonneg _
  have hZ : (8 : ℤ) * ((a : ℤ) * (b : ℤ) + (c : ℤ) * (d : ℤ)) ≤ ((a : ℤ) + (b : ℤ) + (c : ℤ) + (d : ℤ)) ^ 2 := by
    linarith
  exact_mod_cast hZ

private lemma two_bip_general_bound (a b c d : ℕ) :
    (8 : ℤ) * ((a : ℤ) * (b : ℤ) + (c : ℤ) * (d : ℤ)) ≤
      ((a : ℤ) + (b : ℤ) + (c : ℤ) + (d : ℤ)) ^ 2 +
      (((a : ℤ) + (b : ℤ)) - ((c : ℤ) + (d : ℤ))) ^ 2 := by
  have h1 : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := sq_nonneg _
  have h2 : (0 : ℤ) ≤ ((c : ℤ) - (d : ℤ)) ^ 2 := sq_nonneg _
  linarith

private lemma prop44_arith_ord (e x n : ℕ) (h1 : 4 * e ≤ x ^ 2) (h2 : 5 * x ≤ 2 * n) :
    25 * e ≤ n ^ 2 := by
  have hsq : (5 * x) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2 2
  have h3 : 25 * x ^ 2 ≤ 4 * n ^ 2 := by linarith
  omega

private lemma prop44_arith_gen1 (e m d n : ℕ) (h1 : 4 * e ≤ m ^ 2 + d ^ 2)
    (h2 : 48 * m ≤ 19 * n) (h3 : 18 * d ≤ n) : 25 * e ≤ n ^ 2 := by
  have hm : (48 * m) ^ 2 ≤ (19 * n) ^ 2 := Nat.pow_le_pow_left h2 2
  have hd : (18 * d) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h3 2
  have hm' : 2304 * m ^ 2 ≤ 361 * n ^ 2 := by linarith
  have hd' : 324 * d ^ 2 ≤ n ^ 2 := by linarith
  omega

private lemma prop44_arith_gen2 (e x d n : ℕ) (h1 : 4 * e ≤ x ^ 2 + d ^ 2)
    (h2 : 18 * x ≤ 7 * n) (h3 : 18 * d ≤ n) : 25 * e ≤ n ^ 2 := by
  have hx : (18 * x) ^ 2 ≤ (7 * n) ^ 2 := Nat.pow_le_pow_left h2 2
  have hd : (18 * d) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h3 2
  have hx' : 324 * x ^ 2 ≤ 49 * n ^ 2 := by linarith
  have hd' : 324 * d ^ 2 ≤ n ^ 2 := by linarith
  omega

private lemma prop44_sparse_half {n : ℕ} (G : SimpleGraph (Fin n))
    (VT Vxj Vyk Vxk Vyj Vx Vy : Finset (Fin n))
    (hdisj_T_C : Disjoint VT (Vxj ∪ Vyk ∪ Vxk ∪ Vyj))
    (hdisj_TC_XY : Disjoint (VT ∪ (Vxj ∪ Vyk ∪ Vxk ∪ Vyj)) (Vx ∪ Vy))
    (hdisj_Vx_Vy : Disjoint Vx Vy)
    (hC_card : (Vxj ∪ Vyk ∪ Vxk ∪ Vyj).card = Vxj.card + Vyk.card + Vxk.card + Vyj.card)
    (hT_iso : ∀ u ∈ VT, ∀ v ∈ VT ∪ (Vxj ∪ Vyk ∪ Vxk ∪ Vyj) ∪ (Vx ∪ Vy), ¬ G.Adj u v)
    (hC_cov : ∀ u ∈ Vxj ∪ Vyk ∪ Vxk ∪ Vyj, ∀ v ∈ Vxj ∪ Vyk ∪ Vxk ∪ Vyj, G.Adj u v →
      (u ∈ Vxj ∧ v ∈ Vyk) ∨ (u ∈ Vyk ∧ v ∈ Vxj) ∨ (u ∈ Vxk ∧ v ∈ Vyj) ∨ (u ∈ Vyj ∧ v ∈ Vxk))
    (hAll_cov : ∀ Sx ⊆ Vx, ∀ Sy ⊆ Vy,
      ∀ u ∈ (Vxj ∪ Vyk ∪ Vxk ∪ Vyj) ∪ (Sx ∪ Sy),
      ∀ v ∈ (Vxj ∪ Vyk ∪ Vxk ∪ Vyj) ∪ (Sx ∪ Sy), G.Adj u v →
        (u ∈ Vxj ∪ Sy ∧ v ∈ Vyk ∪ Sx) ∨ (u ∈ Vyk ∪ Sx ∧ v ∈ Vxj ∪ Sy) ∨
        (u ∈ Vxk ∪ Sy ∧ v ∈ Vyj ∪ Sx) ∨ (u ∈ Vyj ∪ Sx ∧ v ∈ Vxk ∪ Sy))
    (hdisj_xj_Vy : Disjoint Vxj Vy) (hdisj_yk_Vx : Disjoint Vyk Vx)
    (hdisj_xk_Vy : Disjoint Vxk Vy) (hdisj_yj_Vx : Disjoint Vyj Vx)
    (henough : n / 2 ≤ VT.card + (Vxj.card + Vyk.card + Vxk.card + Vyj.card) + (Vx.card + Vy.card))
    (hcond :
      (Vxk.card ≤ Vxj.card ∧ Vyk.card ≤ Vyj.card ∧ 10 * VT.card ≥ n ∧
        5 * (2 * (n / 2 - VT.card) - (Vxj.card + Vyk.card + Vxk.card + Vyj.card)) ≤ 2 * n) ∨
      (48 * VT.card ≥ 5 * n ∧
        18 * (2 * (n / 2 - VT.card) - (Vxj.card + Vyk.card + Vxk.card + Vyj.card)) ≤ 7 * n ∧
        18 * ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ)) ≤ (n : ℤ) ∧
        18 * ((Vxk.card + Vyj.card : ℤ) - (Vxj.card + Vyk.card : ℤ)) ≤ (n : ℤ))) :
    HasSparseHalf G := by
  classical
  let C := Vxj ∪ Vyk ∪ Vxk ∪ Vyj
  let c := Vxj.card + Vyk.card + Vxk.card + Vyj.card
  by_cases hTbig : n / 2 ≤ VT.card
  · obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hTbig
    apply hasSparseHalf_of_dirEdges S hScard
    have hzero : dirEdges G S = 0 := by
      unfold dirEdges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      exact hT_iso u (hST hp.1) v (Finset.mem_union_left _ (Finset.mem_union_left _ (hST hp.2))) hadj
    rw [hzero]; simp
  let m := n / 2 - VT.card
  by_cases hmc : m ≤ c
  · obtain ⟨F', hF'C, hF'card, havg⟩ := exists_subset_averaging G C m (by rw [hC_card]; exact hmc)
    rw [hC_card] at havg
    have hdisj_TF' : Disjoint VT F' := Disjoint.mono_right hF'C hdisj_T_C
    apply hasSparseHalf_of_dirEdges (VT ∪ F')
    · rw [Finset.card_union_of_disjoint hdisj_TF', hF'card]; omega
    · have hiso : dirEdges G (VT ∪ F') = dirEdges G F' :=
        dirEdges_union_isolated G VT F' fun u hu v hv =>
          hT_iso u hu v (by
            rcases Finset.mem_union.mp hv with hv | hv
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hF'C hv)))
      rw [hiso]
      by_cases hm2 : m < 2
      · rw [dirEdges_eq_zero_of_card_le_one G (by omega)]; simp
      have hc2 : 2 ≤ c := by omega
      have hcc_pos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
      have hC_edges : dirEdges G C ≤ 2 * (Vxj.card * Vyk.card + Vxk.card * Vyj.card) :=
        dirEdges_two_bip G C Vxj Vyk Vxk Vyj hC_cov
      have hm_step : m * (m - 1) * c ^ 2 ≤ m ^ 2 * (c * (c - 1)) := by
        have h1 : (m - 1) * c ≤ m * (c - 1) := by
          have e1 : (m - 1) * c + c = m * c := by
            calc (m - 1) * c + c = (m - 1 + 1) * c := by ring
              _ = m * c := by rw [show m - 1 + 1 = m by omega]
          have e2 : m * (c - 1) + m = m * c := by
            calc m * (c - 1) + m = m * (c - 1 + 1) := by ring
              _ = m * c := by rw [show c - 1 + 1 = c by omega]
          omega
        calc m * (m - 1) * c ^ 2 = m * c * ((m - 1) * c) := by ring
          _ ≤ m * c * (m * (c - 1)) := Nat.mul_le_mul_left _ h1
          _ = m ^ 2 * (c * (c - 1)) := by ring
      rcases hcond with ⟨hx, hy, hT10, _⟩ | ⟨hT48, _, hd1, hd2⟩
      · have h4C : 4 * dirEdges G C ≤ c ^ 2 := by
          have h8 : 8 * (Vxj.card * Vyk.card + Vxk.card * Vyj.card) ≤ c ^ 2 :=
            two_bip_ordered_bound Vxj.card Vyk.card Vxk.card Vyj.card hx hy
          omega
        have h4F' : 4 * dirEdges G F' ≤ m ^ 2 := by
          have h1 : c * (c - 1) * (4 * dirEdges G F') ≤ c * (c - 1) * m ^ 2 := by
            calc c * (c - 1) * (4 * dirEdges G F')
                = 4 * (c * (c - 1) * dirEdges G F') := by ring
              _ ≤ 4 * (m * (m - 1) * dirEdges G C) := Nat.mul_le_mul_left 4 havg
              _ = m * (m - 1) * (4 * dirEdges G C) := by ring
              _ ≤ m * (m - 1) * c ^ 2 := Nat.mul_le_mul_left _ h4C
              _ ≤ m ^ 2 * (c * (c - 1)) := hm_step
              _ = c * (c - 1) * m ^ 2 := by ring
          exact Nat.le_of_mul_le_mul_left h1 hcc_pos
        exact prop44_arith_ord (dirEdges G F') m n h4F' (by omega)
      · let d : ℕ := Int.natAbs ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ))
        have hd_sq : (d : ℤ) ^ 2 = ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ)) ^ 2 :=
          Int.natAbs_sq _
        have h4C : 4 * dirEdges G C ≤ c ^ 2 + d ^ 2 := by
          have h8 := two_bip_general_bound Vxj.card Vyk.card Vxk.card Vyj.card
          have hZ : (4 * (dirEdges G C : ℤ)) ≤ (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
            rw [hd_sq]
            have hCZ : (dirEdges G C : ℤ) ≤ 2 * ((Vxj.card : ℤ) * (Vyk.card : ℤ) + (Vxk.card : ℤ) * (Vyj.card : ℤ)) := by
              exact_mod_cast hC_edges
            have hcZ : (c : ℤ) = (Vxj.card : ℤ) + (Vyk.card : ℤ) + (Vxk.card : ℤ) + (Vyj.card : ℤ) := by
              dsimp only [c]; push_cast; ring
            rw [hcZ]; linarith
          exact_mod_cast hZ
        have h4F' : 4 * dirEdges G F' ≤ m ^ 2 + d ^ 2 := by
          have h1 : c * (c - 1) * (4 * dirEdges G F') ≤ c * (c - 1) * (m ^ 2 + d ^ 2) := by
            have hmc_mul : m * (m - 1) ≤ c * (c - 1) := Nat.mul_le_mul hmc (Nat.sub_le_sub_right hmc 1)
            calc c * (c - 1) * (4 * dirEdges G F')
                = 4 * (c * (c - 1) * dirEdges G F') := by ring
              _ ≤ 4 * (m * (m - 1) * dirEdges G C) := Nat.mul_le_mul_left 4 havg
              _ = m * (m - 1) * (4 * dirEdges G C) := by ring
              _ ≤ m * (m - 1) * (c ^ 2 + d ^ 2) := Nat.mul_le_mul_left _ h4C
              _ = m * (m - 1) * c ^ 2 + m * (m - 1) * d ^ 2 := by ring
              _ ≤ m ^ 2 * (c * (c - 1)) + c * (c - 1) * d ^ 2 :=
                  Nat.add_le_add hm_step (Nat.mul_le_mul_right _ hmc_mul)
              _ = c * (c - 1) * (m ^ 2 + d ^ 2) := by ring
          exact Nat.le_of_mul_le_mul_left h1 hcc_pos
        exact prop44_arith_gen1 (dirEdges G F') m d n h4F' (by omega) (by omega)
  · have hZle : m - c ≤ (Vx ∪ Vy).card := by
      rw [Finset.card_union_of_disjoint hdisj_Vx_Vy]; omega
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hZle
    let Sx := Z ∩ Vx
    let Sy := Z ∩ Vy
    have hZ_eq : Z = Sx ∪ Sy := by
      ext u
      simp only [Sx, Sy, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hu
        rcases Finset.mem_union.mp (hZsub hu) with hx | hy
        · exact Or.inl ⟨hu, hx⟩
        · exact Or.inr ⟨hu, hy⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj_SxSy : Disjoint Sx Sy :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_Vx_Vy
    have hSxSy_card : Sx.card + Sy.card = m - c := by
      rw [← Finset.card_union_of_disjoint hdisj_SxSy, ← hZ_eq, hZcard]
    have hdisj_TC_Z : Disjoint (VT ∪ C) Z := Disjoint.mono_right hZsub hdisj_TC_XY
    apply hasSparseHalf_of_dirEdges ((VT ∪ C) ∪ Z)
    · rw [Finset.card_union_of_disjoint hdisj_TC_Z, Finset.card_union_of_disjoint hdisj_T_C,
          hC_card, hZcard]
      omega
    · have hiso : dirEdges G ((VT ∪ C) ∪ Z) = dirEdges G (C ∪ Z) := by
        rw [Finset.union_assoc]
        exact dirEdges_union_isolated G VT (C ∪ Z) fun u hu v hv =>
          hT_iso u hu v (by
            rcases Finset.mem_union.mp hv with hv | hv
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
            · rcases Finset.mem_union.mp hv with hv | hv
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
              · exact Finset.mem_union_right _ (hZsub hv))
      rw [hiso, hZ_eq]
      have hbip := dirEdges_two_bip G (C ∪ (Sx ∪ Sy)) (Vxj ∪ Sy) (Vyk ∪ Sx) (Vxk ∪ Sy) (Vyj ∪ Sx)
        (hAll_cov Sx Finset.inter_subset_right Sy Finset.inter_subset_right)
      have hc1 : (Vxj ∪ Sy).card = Vxj.card + Sy.card :=
        Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hdisj_xj_Vy)
      have hc2 : (Vyk ∪ Sx).card = Vyk.card + Sx.card :=
        Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hdisj_yk_Vx)
      have hc3 : (Vxk ∪ Sy).card = Vxk.card + Sy.card :=
        Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hdisj_xk_Vy)
      have hc4 : (Vyj ∪ Sx).card = Vyj.card + Sx.card :=
        Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hdisj_yj_Vx)
      rw [hc1, hc2, hc3, hc4] at hbip
      have hsum_h : (Vxj.card + Sy.card) + (Vyk.card + Sx.card) + (Vxk.card + Sy.card) + (Vyj.card + Sx.card) =
          2 * m - c := by omega
      rcases hcond with ⟨hx, hy, _, h2mc⟩ | ⟨_, h2mc, hd1, hd2⟩
      · have h8 := two_bip_ordered_bound (Vxj.card + Sy.card) (Vyk.card + Sx.card)
          (Vxk.card + Sy.card) (Vyj.card + Sx.card) (by omega) (by omega)
        rw [hsum_h] at h8
        exact prop44_arith_ord (dirEdges G (C ∪ (Sx ∪ Sy))) (2 * m - c) n (by omega) h2mc
      · let d : ℕ := Int.natAbs ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ))
        have hd_sq : (d : ℤ) ^ 2 = ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ)) ^ 2 :=
          Int.natAbs_sq _
        have h8 := two_bip_general_bound (Vxj.card + Sy.card) (Vyk.card + Sx.card)
          (Vxk.card + Sy.card) (Vyj.card + Sx.card)
        have h4 : 4 * dirEdges G (C ∪ (Sx ∪ Sy)) ≤ (2 * m - c) ^ 2 + d ^ 2 := by
          have hZ : (4 * (dirEdges G (C ∪ (Sx ∪ Sy)) : ℤ)) ≤ ((2 * m - c : ℕ) : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
            rw [hd_sq]
            have hbipZ : (dirEdges G (C ∪ (Sx ∪ Sy)) : ℤ) ≤
                2 * (((Vxj.card + Sy.card : ℕ) : ℤ) * ((Vyk.card + Sx.card : ℕ) : ℤ) +
                     ((Vxk.card + Sy.card : ℕ) : ℤ) * ((Vyj.card + Sx.card : ℕ) : ℤ)) := by
              exact_mod_cast hbip
            have hsumZ : ((Vxj.card + Sy.card : ℕ) : ℤ) + ((Vyk.card + Sx.card : ℕ) : ℤ) +
                ((Vxk.card + Sy.card : ℕ) : ℤ) + ((Vyj.card + Sx.card : ℕ) : ℤ) = ((2 * m - c : ℕ) : ℤ) := by
              exact_mod_cast hsum_h
            have hdiffZ : (((Vxj.card + Sy.card : ℕ) : ℤ) + ((Vyk.card + Sx.card : ℕ) : ℤ)) -
                (((Vxk.card + Sy.card : ℕ) : ℤ) + ((Vyj.card + Sx.card : ℕ) : ℤ)) =
                ((Vxj.card + Vyk.card : ℤ) - (Vxk.card + Vyj.card : ℤ)) := by
              push_cast; ring
            rw [hsumZ, hdiffZ] at h8
            linarith
          exact_mod_cast hZ
        exact prop44_arith_gen2 (dirEdges G (C ∪ (Sx ∪ Sy))) (2 * m - c) d n h4 h2mc (by omega)

-- Stage 4: Proposition 4.5 + Degree helpers + Main Theorem (Corollary 4.6)

private lemma prop45_side {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (I VΓ : Finset (Fin n))
    (hdisj_I_VΓ : Disjoint I VΓ)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hVΓ_gamma : ∀ u ∈ VΓ, (∃ j, f u = .red j) ∨ (∃ k, f u = .blue k) ∨ (∃ l, f u = .green l))
    (hI_big : n - VΓ.card ≤ 2 * I.card)
    (hdeg_cross : I.card < n / 2 → ∀ u ∈ VΓ, 48 * (I.filter (fun v => G.Adj u v)).card + 48 * (n / 2 - I.card) ≤ 13 * n) :
    HasSparseHalf G := by
  classical
  by_cases hIhalf : n / 2 ≤ I.card
  · obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hIhalf
    apply hasSparseHalf_of_dirEdges S hScard
    have hzero : dirEdges G S = 0 := by
      unfold dirEdges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ hp hadj
      rw [Finset.mem_product] at hp
      exact hI_indep u (hSI hp.1) v (hSI hp.2) hadj
    rw [hzero]; simp
  let m := n / 2 - I.card
  have h2m_le : 2 * m ≤ VΓ.card := by omega
  obtain ⟨W, hWVΓ, hWcard⟩ := Finset.exists_subset_card_eq h2m_le
  obtain ⟨Q, hQW, hQcard, hQedge⟩ := andrasfai_sparse_half hi G dY dR f hblow W
    (fun u hu => hVΓ_gamma u (hWVΓ hu)) m hWcard
  have hQsub : Q ⊆ VΓ := Finset.Subset.trans hQW hWVΓ
  have hdisj_IQ : Disjoint I Q := Disjoint.mono_right hQsub hdisj_I_VΓ
  apply hasSparseHalf_of_dirEdges (I ∪ Q)
  · rw [Finset.card_union_of_disjoint hdisj_IQ, hQcard]; omega
  · have hdir : dirEdges G (I ∪ Q) ≤ dirEdges G Q + 2 * ∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card := by
      unfold dirEdges
      have hsub : ((I ∪ Q) ×ˢ (I ∪ Q)).filter (fun p => G.Adj p.1 p.2) ⊆
          ((Q ×ˢ Q).filter (fun p => G.Adj p.1 p.2)) ∪
          (((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)) ∪ ((I ×ˢ Q).filter (fun p => G.Adj p.1 p.2))) := by
        rintro ⟨u, v⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_union] at hp
        rcases hp.1.1 with hu | hu <;> rcases hp.1.2 with hv | hv
        · exact absurd hp.2 (hI_indep u hu v hv)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hp.2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hp.2⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hp.2⟩)
      have hQI : ((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)).card =
          ∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      have hIQ : ((I ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card =
          ((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
        · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · rintro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(v, u), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
      calc (((I ∪ Q) ×ˢ (I ∪ Q)).filter (fun p => G.Adj p.1 p.2)).card
          ≤ (((Q ×ˢ Q).filter (fun p => G.Adj p.1 p.2)) ∪
             (((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)) ∪ ((I ×ˢ Q).filter (fun p => G.Adj p.1 p.2)))).card :=
            Finset.card_le_card hsub
        _ ≤ ((Q ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card +
            (((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)) ∪ ((I ×ˢ Q).filter (fun p => G.Adj p.1 p.2))).card :=
            Finset.card_union_le _ _
        _ ≤ ((Q ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card +
            (((Q ×ˢ I).filter (fun p => G.Adj p.1 p.2)).card + ((I ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = ((Q ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card +
            2 * ∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card := by rw [hIQ, hQI]; ring
    have hsum_cross : 48 * (∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card) + 48 * m * m ≤ 13 * n * m := by
      have h1 : ∑ u ∈ Q, (48 * (I.filter (fun v => G.Adj u v)).card + 48 * m) ≤ ∑ _u ∈ Q, 13 * n :=
        Finset.sum_le_sum fun u hu => hdeg_cross (by omega) u (hQsub hu)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
          hQcard, smul_eq_mul, smul_eq_mul] at h1
      nlinarith
    have h1200 : 1200 * dirEdges G (I ∪ Q) ≤ 48 * n ^ 2 := by
      have h1 : (1200 * dirEdges G (I ∪ Q) : ℤ) ≤ 48 * (n : ℤ) ^ 2 := by
        have hdirZ : (dirEdges G (I ∪ Q) : ℤ) ≤ (dirEdges G Q : ℤ) +
            2 * (∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card : ℤ) := by exact_mod_cast hdir
        have hQedgeZ : (25 : ℤ) * (dirEdges G Q : ℤ) ≤ 4 * (m : ℤ) ^ 2 := by exact_mod_cast hQedge
        have hsumZ : (48 : ℤ) * (∑ u ∈ Q, (I.filter (fun v => G.Adj u v)).card : ℤ) +
            48 * (m : ℤ) * (m : ℤ) ≤ 13 * (n : ℤ) * (m : ℤ) := by exact_mod_cast hsum_cross
        nlinarith [sq_nonneg (4416 * (m : ℤ) - 650 * (n : ℤ))]
      exact_mod_cast h1
    omega

private lemma vega_deg_of_allowed {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hblow : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (v : VegaVertex i) (S : Finset (Fin n)) (hall : VegaAllowed dY dR v)
    (hS : ∀ w : Fin n, w ∈ S ↔ (VegaForward v (f w) ∨ VegaForward (f w) v)) :
    n < 3 * S.card := by
  obtain ⟨u, hu⟩ := hblow.2.1 v hall
  have hnb : G.neighborSet u = (↑S : Set (Fin n)) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SetLike.mem_coe, hS w]
    rw [hblow.2.2, hu]
    exact ⟨fun h => h.2.2, fun h => ⟨hu ▸ hblow.1 u, hblow.1 w, h⟩⟩
  have := hdeg u
  rwa [hnb, Set.ncard_coe_finset] at this

private lemma vega_edge_sum_bound {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hblow : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (u₀ v₀ : VegaVertex i) (hu₀ : VegaAllowed dY dR u₀) (hv₀ : VegaAllowed dY dR v₀)
    (A B C D E : Finset (Fin n))
    (hdisj_nb : ∀ w : Fin n,
      (VegaForward u₀ (f w) ∨ VegaForward (f w) u₀) →
      (VegaForward v₀ (f w) ∨ VegaForward (f w) v₀) → False)
    (hcov_u : ∀ w : Fin n, (VegaForward u₀ (f w) ∨ VegaForward (f w) u₀) → w ∈ A ∪ (B ∪ C ∪ D ∪ E))
    (hcov_v : ∀ w : Fin n, (VegaForward v₀ (f w) ∨ VegaForward (f w) v₀) → w ∈ A ∪ (B ∪ C ∪ D ∪ E)) :
    2 * n < 3 * (A.card + (B.card + C.card + D.card + E.card)) := by
  classical
  obtain ⟨u, hu⟩ := hblow.2.1 u₀ hu₀
  obtain ⟨v, hv⟩ := hblow.2.1 v₀ hv₀
  let Su := Finset.univ.filter (fun w => G.Adj u w)
  let Sv := Finset.univ.filter (fun w => G.Adj v w)
  have hSu : n < 3 * Su.card := by
    have := hdeg u
    have hnb : G.neighborSet u = (↑Su : Set (Fin n)) := by ext w; simp [Su]
    rwa [hnb, Set.ncard_coe_finset] at this
  have hSv : n < 3 * Sv.card := by
    have := hdeg v
    have hnb : G.neighborSet v = (↑Sv : Set (Fin n)) := by ext w; simp [Sv]
    rwa [hnb, Set.ncard_coe_finset] at this
  have hdisj_uv : Disjoint Su Sv := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := ((hblow.2.2 u w).mp (Finset.mem_filter.mp hw1).2).2.2
    have h2 := ((hblow.2.2 v w).mp (Finset.mem_filter.mp hw2).2).2.2
    rw [hu] at h1; rw [hv] at h2
    exact hdisj_nb w h1 h2
  have hsub_uv : Su ∪ Sv ⊆ A ∪ (B ∪ C ∪ D ∪ E) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · have h1 := ((hblow.2.2 u w).mp (Finset.mem_filter.mp hw).2).2.2
      rw [hu] at h1; exact hcov_u w h1
    · have h2 := ((hblow.2.2 v w).mp (Finset.mem_filter.mp hw).2).2.2
      rw [hv] at h2; exact hcov_v w h2
  have hcard_le : Su.card + Sv.card ≤ A.card + (B.card + C.card + D.card + E.card) := by
    rw [← Finset.card_union_of_disjoint hdisj_uv]
    calc (Su ∪ Sv).card ≤ (A ∪ (B ∪ C ∪ D ∪ E)).card := Finset.card_le_card hsub_uv
      _ ≤ A.card + (B ∪ C ∪ D ∪ E).card := Finset.card_union_le _ _
      _ ≤ A.card + (B.card + C.card + D.card + E.card) := by
          have := Finset.card_union_le (B ∪ C ∪ D) E
          have := Finset.card_union_le (B ∪ C) D
          have := Finset.card_union_le B C
          omega
  omega

private lemma vega_cycle_cov {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hblow : VegaBlowup G dY dR f)
    (c₁ c₂ : VegaColor)
    (Sx : Finset (Fin n)) (hSx : Sx ⊆ Finset.univ.filter (fun u => f u = .apexX))
    (Sy : Finset (Fin n)) (hSy : Sy ⊆ Finset.univ.filter (fun u => f u = .apexY)) :
    let X1 := Finset.univ.filter (fun u => f u = .cycleX c₁)
    let Y2 := Finset.univ.filter (fun u => f u = .cycleY c₂)
    let X2 := Finset.univ.filter (fun u => f u = .cycleX c₂)
    let Y1 := Finset.univ.filter (fun u => f u = .cycleY c₁)
    ∀ u ∈ (X1 ∪ Y2 ∪ X2 ∪ Y1) ∪ (Sx ∪ Sy),
    ∀ v ∈ (X1 ∪ Y2 ∪ X2 ∪ Y1) ∪ (Sx ∪ Sy), G.Adj u v →
      (u ∈ X1 ∪ Sy ∧ v ∈ Y2 ∪ Sx) ∨ (u ∈ Y2 ∪ Sx ∧ v ∈ X1 ∪ Sy) ∨
      (u ∈ X2 ∪ Sy ∧ v ∈ Y1 ∪ Sx) ∨ (u ∈ Y1 ∪ Sx ∧ v ∈ X2 ∪ Sy) := by
  intro X1 Y2 X2 Y1 u hu v hv hadj
  rw [hblow.2.2] at hadj
  have hSx' : ∀ w ∈ Sx, f w = .apexX := fun w hw => (Finset.mem_filter.mp (hSx hw)).2
  have hSy' : ∀ w ∈ Sy, f w = .apexY := fun w hw => (Finset.mem_filter.mp (hSy hw)).2
  have hno : ∀ a b : VegaVertex i, f u = a → f v = b → ¬ (VegaForward a b ∨ VegaForward b a) → False := by
    intro a b ha hb h; have := hadj.2.2; rw [ha, hb] at this; exact h this
  simp only [Finset.mem_union] at hu hv ⊢
  rcases hu with (((hu | hu) | hu) | hu) | (hu | hu) <;>
  rcases hv with (((hv | hv) | hv) | hv) | (hv | hv)
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inl ⟨Or.inl hu, Or.inl hv⟩
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inl ⟨Or.inl hu, Or.inr hv⟩
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (hSy' v hv) (by simp [VegaForward])
  · exact Or.inr (Or.inl ⟨Or.inl hu, Or.inl hv⟩)
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (hSx' v hv) (by simp [VegaForward])
  · exact Or.inr (Or.inl ⟨Or.inl hu, Or.inr hv⟩)
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl hu, Or.inl hv⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl hu, Or.inr hv⟩))
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (hSy' v hv) (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inl hu, Or.inl hv⟩))
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (Finset.mem_filter.mp hu).2 (hSx' v hv) (by simp [VegaForward])
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inl hu, Or.inr hv⟩))
  · exact Or.inr (Or.inl ⟨Or.inr hu, Or.inl hv⟩)
  · exfalso; exact hno _ _ (hSx' u hu) (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inr hu, Or.inl hv⟩))
  · exfalso; exact hno _ _ (hSx' u hu) (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exfalso; exact hno _ _ (hSx' u hu) (hSx' v hv) (by simp [VegaForward])
  · exact Or.inr (Or.inl ⟨Or.inr hu, Or.inr hv⟩)
  · exfalso; exact hno _ _ (hSy' u hu) (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inl ⟨Or.inr hu, Or.inl hv⟩
  · exfalso; exact hno _ _ (hSy' u hu) (Finset.mem_filter.mp hv).2 (by simp [VegaForward])
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr hu, Or.inl hv⟩))
  · exact Or.inl ⟨Or.inr hu, Or.inr hv⟩
  · exfalso; exact hno _ _ (hSy' u hu) (hSy' v hv) (by simp [VegaForward])

private lemma vega_case1_small {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy : Finset (Fin n))
    (hVR : VR = Finset.univ.filter (fun u => ∃ j, f u = .red j))
    (hVB : VB = Finset.univ.filter (fun u => ∃ k, f u = .blue k))
    (hVG : VG = Finset.univ.filter (fun u => ∃ l, f u = .green l))
    (hVxr : Vxr = Finset.univ.filter (fun u => f u = .cycleX .red))
    (hVxb : Vxb = Finset.univ.filter (fun u => f u = .cycleX .blue))
    (hVxg : Vxg = Finset.univ.filter (fun u => f u = .cycleX .green))
    (hVyr : Vyr = Finset.univ.filter (fun u => f u = .cycleY .red))
    (hVyb : Vyb = Finset.univ.filter (fun u => f u = .cycleY .blue))
    (hVyg : Vyg = Finset.univ.filter (fun u => f u = .cycleY .green))
    (hVx : Vx = Finset.univ.filter (fun u => f u = .apexX))
    (hVy : Vy = Finset.univ.filter (fun u => f u = .apexY))
    (hdisj_Nx_VΓ : Disjoint (Vxr ∪ Vxb ∪ Vxg ∪ Vy) (VR ∪ VB ∪ VG))
    (hdisj_Ny_VΓ : Disjoint (Vyr ∪ Vyb ∪ Vyg ∪ Vx) (VR ∪ VB ∪ VG))
    (hVΓ_card : (VR ∪ VB ∪ VG).card = VR.card + VB.card + VG.card)
    (hNx_card : (Vxr ∪ Vxb ∪ Vxg ∪ Vy).card = Vxr.card + Vxb.card + Vxg.card + Vy.card)
    (hNy_card : (Vyr ∪ Vyb ∪ Vyg ∪ Vx).card = Vyr.card + Vyb.card + Vyg.card + Vx.card)
    (htotal_n : (VR ∪ VB ∪ VG).card + (Vxr ∪ Vxb ∪ Vxg ∪ Vy).card + (Vyr ∪ Vyb ∪ Vyg ∪ Vx).card = n)
    (hdeg_xr : n < 3 * (VR.card + Vyb.card + Vyg.card + Vx.card))
    (hdeg_xb : n < 3 * (VB.card + Vyr.card + Vyg.card + Vx.card))
    (hdeg_xg : n < 3 * (VG.card + Vyr.card + Vyb.card + Vx.card))
    (hdeg_yr : n < 3 * (VR.card + Vxb.card + Vxg.card + Vy.card))
    (hdeg_yb : n < 3 * (VB.card + Vxr.card + Vxg.card + Vy.card))
    (hdeg_yg : n < 3 * (VG.card + Vxr.card + Vxb.card + Vy.card))
    (hsmall : 48 * VR.card ≤ 5 * n ∧ 48 * VB.card ≤ 5 * n ∧ 48 * VG.card ≤ 5 * n) :
    HasSparseHalf G := by
  classical
  subst hVR hVB hVG hVxr hVxb hVxg hVyr hVyb hVyg hVx hVy
  set VR := Finset.univ.filter (fun u => ∃ j, f u = .red j)
  set VB := Finset.univ.filter (fun u => ∃ k, f u = .blue k)
  set VG := Finset.univ.filter (fun u => ∃ l, f u = .green l)
  set Vxr := Finset.univ.filter (fun u => f u = .cycleX .red)
  set Vxb := Finset.univ.filter (fun u => f u = .cycleX .blue)
  set Vxg := Finset.univ.filter (fun u => f u = .cycleX .green)
  set Vyr := Finset.univ.filter (fun u => f u = .cycleY .red)
  set Vyb := Finset.univ.filter (fun u => f u = .cycleY .blue)
  set Vyg := Finset.univ.filter (fun u => f u = .cycleY .green)
  set Vx := Finset.univ.filter (fun u => f u = .apexX)
  set Vy := Finset.univ.filter (fun u => f u = .apexY)
  set VΓ := VR ∪ VB ∪ VG
  set Nx := Vxr ∪ Vxb ∪ Vxg ∪ Vy
  set Ny := Vyr ∪ Vyb ∪ Vyg ∪ Vx
  have hVΓ_gamma : ∀ u ∈ VΓ, (∃ j, f u = .red j) ∨ (∃ k, f u = .blue k) ∨ (∃ l, f u = .green l) := by
    intro u hu
    simp only [VΓ, VR, VB, VG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  by_cases hxy : Ny.card ≤ Nx.card
  · apply prop45_side hi G dY dR f hblow Nx VΓ hdisj_Nx_VΓ
    · intro u hu v hv hadj
      rw [hblow.2.2] at hadj
      simp only [Nx, Vxr, Vxb, Vxg, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hu with ((h1 | h1) | h1) | h1 <;> rcases hv with ((h2 | h2) | h2) | h2 <;>
        (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this)
    · exact hVΓ_gamma
    · omega
    · intro hlt u hu
      rcases hVΓ_gamma u hu with ⟨j, hj⟩ | ⟨k, hk⟩ | ⟨l, hl⟩
      · have hsub : Nx.filter (fun v => G.Adj u v) = Vxr := by
          ext v; simp only [Nx, Vxr, Vxb, Vxg, Vy, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hj]; cases hfv : f v with
          | cycleX c => have hall := hj ▸ hblow.1 u; simp only [VegaAllowed] at hall; cases c <;> simp [VegaAdj, VegaAllowed, VegaForward, hall]
          | apexY => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega
      · have hsub : Nx.filter (fun v => G.Adj u v) = Vxb := by
          ext v; simp only [Nx, Vxr, Vxb, Vxg, Vy, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hk]; cases hfv : f v with
          | cycleX c => cases c <;> simp [VegaAdj, VegaAllowed, VegaForward]
          | apexY => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega
      · have hsub : Nx.filter (fun v => G.Adj u v) = Vxg := by
          ext v; simp only [Nx, Vxr, Vxb, Vxg, Vy, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hl]; cases hfv : f v with
          | cycleX c => cases c <;> simp [VegaAdj, VegaAllowed, VegaForward]
          | apexY => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega
  · apply prop45_side hi G dY dR f hblow Ny VΓ hdisj_Ny_VΓ
    · intro u hu v hv hadj
      rw [hblow.2.2] at hadj
      simp only [Ny, Vyr, Vyb, Vyg, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hu with ((h1 | h1) | h1) | h1 <;> rcases hv with ((h2 | h2) | h2) | h2 <;>
        (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this)
    · exact hVΓ_gamma
    · omega
    · intro hlt u hu
      rcases hVΓ_gamma u hu with ⟨j, hj⟩ | ⟨k, hk⟩ | ⟨l, hl⟩
      · have hsub : Ny.filter (fun v => G.Adj u v) = Vyr := by
          ext v; simp only [Ny, Vyr, Vyb, Vyg, Vx, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hj]; cases hfv : f v with
          | cycleY c => have hall := hj ▸ hblow.1 u; simp only [VegaAllowed] at hall; cases c <;> simp [VegaAdj, VegaAllowed, VegaForward, hall]
          | apexX => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega
      · have hsub : Ny.filter (fun v => G.Adj u v) = Vyb := by
          ext v; simp only [Ny, Vyr, Vyb, Vyg, Vx, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hk]; cases hfv : f v with
          | cycleY c => cases c <;> simp [VegaAdj, VegaAllowed, VegaForward]
          | apexX => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega
      · have hsub : Ny.filter (fun v => G.Adj u v) = Vyg := by
          ext v; simp only [Ny, Vyr, Vyb, Vyg, Vx, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          rw [hblow.2.2, hl]; cases hfv : f v with
          | cycleY c => cases c <;> simp [VegaAdj, VegaAllowed, VegaForward]
          | apexX => simp [VegaAdj, VegaForward]
          | _ => simp [VegaAdj, VegaForward]
        rw [hsub]; omega

private lemma vega_case2_VR {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G)
    (VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy : Finset (Fin n))
    (hVR : VR = Finset.univ.filter (fun u => ∃ j, f u = .red j))
    (hVB : VB = Finset.univ.filter (fun u => ∃ k, f u = .blue k))
    (hVG : VG = Finset.univ.filter (fun u => ∃ l, f u = .green l))
    (hVxr : Vxr = Finset.univ.filter (fun u => f u = .cycleX .red))
    (hVxb : Vxb = Finset.univ.filter (fun u => f u = .cycleX .blue))
    (hVxg : Vxg = Finset.univ.filter (fun u => f u = .cycleX .green))
    (hVyr : Vyr = Finset.univ.filter (fun u => f u = .cycleY .red))
    (hVyb : Vyb = Finset.univ.filter (fun u => f u = .cycleY .blue))
    (hVyg : Vyg = Finset.univ.filter (fun u => f u = .cycleY .green))
    (hVx : Vx = Finset.univ.filter (fun u => f u = .apexX))
    (hVy : Vy = Finset.univ.filter (fun u => f u = .apexY))
    (hcenter : (dR = false ∧ 15 * (Vx.card + Vy.card) ≤ n) ∨ (dR = true ∧ 18 * (Vx.card + Vy.card) ≤ n))
    (hVΓ_card : (VR ∪ VB ∪ VG).card = VR.card + VB.card + VG.card)
    (htotal_card : VR.card + VB.card + VG.card + (Vxr.card + Vxb.card + Vxg.card + Vy.card) +
      (Vyr.card + Vyb.card + Vyg.card + Vx.card) = n)
    (hVΓ_upper : 3 * (VR ∪ VB ∪ VG).card ≤ n + 3 * (Vx.card + Vy.card))
    (hdeg_xr : n < 3 * (VR.card + Vyb.card + Vyg.card + Vx.card))
    (hdeg_xb : n < 3 * (VB.card + Vyr.card + Vyg.card + Vx.card))
    (hdeg_xg : n < 3 * (VG.card + Vyr.card + Vyb.card + Vx.card))
    (hdeg_yr : n < 3 * (VR.card + Vxb.card + Vxg.card + Vy.card))
    (hdeg_yb : n < 3 * (VB.card + Vxr.card + Vxg.card + Vy.card))
    (hdeg_yg : n < 3 * (VG.card + Vxr.card + Vxb.card + Vy.card))
    (hdeg_blast : n < 3 * (VR.card + Vxb.card + Vyb.card))
    (hVR_big : 5 * n < 48 * VR.card) :
    HasSparseHalf G := by
  classical
  subst hVR hVB hVG hVxr hVxb hVxg hVyr hVyb hVyg hVx hVy
  set VR := Finset.univ.filter (fun u => ∃ j, f u = .red j)
  set VB := Finset.univ.filter (fun u => ∃ k, f u = .blue k)
  set VG := Finset.univ.filter (fun u => ∃ l, f u = .green l)
  set Vxr := Finset.univ.filter (fun u => f u = .cycleX .red)
  set Vxb := Finset.univ.filter (fun u => f u = .cycleX .blue)
  set Vxg := Finset.univ.filter (fun u => f u = .cycleX .green)
  set Vyr := Finset.univ.filter (fun u => f u = .cycleY .red)
  set Vyb := Finset.univ.filter (fun u => f u = .cycleY .blue)
  set Vyg := Finset.univ.filter (fun u => f u = .cycleY .green)
  set Vx := Finset.univ.filter (fun u => f u = .apexX)
  set Vy := Finset.univ.filter (fun u => f u = .apexY)
  set VΓ := VR ∪ VB ∪ VG
  have hedge_BG : 2 * n < 3 * (VΓ.card + (Vxb.card + Vyg.card + Vxg.card + Vyb.card)) := by
    apply vega_edge_sum_bound hblow hdeg (.blue ⟨0, by omega⟩) (.green ⟨0, by omega⟩) trivial trivial
      VΓ Vxb Vyg Vxg Vyb
    · intro w h1 h2
      cases hfw : f w with
      | red j => rw [hfw] at h1 h2; simp [VegaForward] at h1 h2; omega
      | blue k => rw [hfw] at h1; simp [VegaForward] at h1
      | green l => rw [hfw] at h2; simp [VegaForward] at h2
      | cycleX c => rw [hfw] at h1 h2; cases c <;> simp [VegaForward] at h1 h2
      | cycleY c => rw [hfw] at h1 h2; cases c <;> simp [VegaForward] at h1 h2
      | apexX => rw [hfw] at h1; simp [VegaForward] at h1
      | apexY => rw [hfw] at h1; simp [VegaForward] at h1
    · intro w h1
      simp only [VΓ, VR, VB, VG, Vxb, Vyg, Vxg, Vyb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hfw : f w with
      | red j => exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
      | blue k => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
      | green l => exact Or.inl (Or.inr ⟨l, rfl⟩)
      | cycleX c => rw [hfw] at h1; cases c <;> simp [VegaForward] at h1 ⊢
      | cycleY c => rw [hfw] at h1; cases c <;> simp [VegaForward] at h1 ⊢
      | apexX => rw [hfw] at h1; simp [VegaForward] at h1
      | apexY => rw [hfw] at h1; simp [VegaForward] at h1
    · intro w h2
      simp only [VΓ, VR, VB, VG, Vxb, Vyg, Vxg, Vyb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hfw : f w with
      | red j => exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
      | blue k => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
      | green l => exact Or.inl (Or.inr ⟨l, rfl⟩)
      | cycleX c => rw [hfw] at h2; cases c <;> simp [VegaForward] at h2 ⊢
      | cycleY c => rw [hfw] at h2; cases c <;> simp [VegaForward] at h2 ⊢
      | apexX => rw [hfw] at h2; simp [VegaForward] at h2
      | apexY => rw [hfw] at h2; simp [VegaForward] at h2
  apply prop44_sparse_half G VR Vxb Vyg Vxg Vyb Vx Vy
  · rw [Finset.disjoint_left]; intro u hu hv
    simp only [VR, Vxb, Vyg, Vxg, Vyb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨_, h1⟩; rcases hv with ((h2 | h2) | h2) | h2 <;> (rw [h1] at h2; cases h2)
  · rw [Finset.disjoint_left]; intro u hu hv
    simp only [VR, Vxb, Vyg, Vxg, Vyb, Vx, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hv with h2 | h2 <;> rcases hu with ⟨_, h1⟩ | (((h1 | h1) | h1) | h1) <;> (rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · have d1 : Disjoint Vxb Vyg := Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
    have d2 : Disjoint (Vxb ∪ Vyg) Vxg := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    have d3 : Disjoint (Vxb ∪ Vyg ∪ Vxg) Vyb := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
         Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩,
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  · intro u hu v hv hadj
    rw [hblow.2.2] at hadj
    simp only [VR, Vxb, Vyg, Vxg, Vyb, Vx, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨_, h1⟩
    rcases hv with (⟨_, h2⟩ | (((h2 | h2) | h2) | h2)) | (h2 | h2) <;>
      (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this)
  · intro u hu v hv hadj
    rw [hblow.2.2] at hadj
    simp only [Vxb, Vyg, Vxg, Vyb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    rcases hu with ((h1 | h1) | h1) | h1 <;> rcases hv with ((h2 | h2) | h2) | h2 <;>
      (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this; try simp [h1, h2])
  · intro Sx hSx Sy hSy
    exact vega_cycle_cov hblow .blue .green Sx hSx Sy hSy
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · have hsum1 : 2 * n < 3 * (2 * VR.card + (Vxb.card + Vyg.card + Vxg.card + Vyb.card) + (Vx.card + Vy.card)) := by
      linarith only [hdeg_xr, hdeg_yr]
    have hsum2 : n < 3 * (Vxb.card + Vyg.card + Vxg.card + Vyb.card + Vx.card + Vy.card) := by
      linarith only [hedge_BG, hVΓ_upper]
    have hhalf : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    linarith only [hsum1, hsum2, hhalf]
  · have hsum1 : 2 * n < 3 * (2 * VR.card + (Vxb.card + Vyg.card + Vxg.card + Vyb.card) + (Vx.card + Vy.card)) := by
      linarith only [hdeg_xr, hdeg_yr]
    have h1 : 3 * (VR.card + Vxb.card + Vyg.card) < n := by
      linarith only [hdeg_yb, hdeg_xg, htotal_card]
    have h2 : 3 * (VR.card + Vxg.card + Vyb.card) < n := by
      linarith only [hdeg_yg, hdeg_xb, htotal_card]
    have hhalf : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    rcases hcenter with ⟨_, h15⟩ | ⟨_, h18⟩
    · left
      have hxb_ge : Vxg.card ≤ Vxb.card := by linarith only [hdeg_blast, hdeg_yr, htotal_card, hdeg_xb, hdeg_yg]
      have hyb_ge : Vyg.card ≤ Vyb.card := by linarith only [hdeg_blast, hdeg_xr, htotal_card, hdeg_yb, hdeg_xg]
      refine ⟨hxb_ge, hyb_ge, ?_, ?_⟩
      · linarith only [hVR_big]
      · have hsub : 5 * (2 * (n / 2 - VR.card) - (Vxb.card + Vyg.card + Vxg.card + Vyb.card)) ≤ 2 * n := by
          clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hdeg_blast hVR_big hedge_BG h1 h2 hxb_ge hyb_ge
          omega
        exact hsub
    · right
      refine ⟨by linarith only [hVR_big], ?_, ?_, ?_⟩
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hdeg_blast hVR_big hedge_BG h1 h2
        omega
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hdeg_blast hVR_big hedge_BG h2 hhalf
        omega
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hdeg_blast hVR_big hedge_BG h1 hhalf
        omega

private lemma vega_case2_VB {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G)
    (VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy : Finset (Fin n))
    (hVR : VR = Finset.univ.filter (fun u => ∃ j, f u = .red j))
    (hVB : VB = Finset.univ.filter (fun u => ∃ k, f u = .blue k))
    (hVG : VG = Finset.univ.filter (fun u => ∃ l, f u = .green l))
    (hVxr : Vxr = Finset.univ.filter (fun u => f u = .cycleX .red))
    (hVxb : Vxb = Finset.univ.filter (fun u => f u = .cycleX .blue))
    (hVxg : Vxg = Finset.univ.filter (fun u => f u = .cycleX .green))
    (hVyr : Vyr = Finset.univ.filter (fun u => f u = .cycleY .red))
    (hVyb : Vyb = Finset.univ.filter (fun u => f u = .cycleY .blue))
    (hVyg : Vyg = Finset.univ.filter (fun u => f u = .cycleY .green))
    (hVx : Vx = Finset.univ.filter (fun u => f u = .apexX))
    (hVy : Vy = Finset.univ.filter (fun u => f u = .apexY))
    (hcenter : (dR = false ∧ 15 * (Vx.card + Vy.card) ≤ n) ∨ (dR = true ∧ 18 * (Vx.card + Vy.card) ≤ n))
    (hVΓ_card : (VR ∪ VB ∪ VG).card = VR.card + VB.card + VG.card)
    (htotal_card : VR.card + VB.card + VG.card + (Vxr.card + Vxb.card + Vxg.card + Vy.card) +
      (Vyr.card + Vyb.card + Vyg.card + Vx.card) = n)
    (hVΓ_upper : 3 * (VR ∪ VB ∪ VG).card ≤ n + 3 * (Vx.card + Vy.card))
    (hdeg_xr : n < 3 * (VR.card + Vyb.card + Vyg.card + Vx.card))
    (hdeg_xb : n < 3 * (VB.card + Vyr.card + Vyg.card + Vx.card))
    (hdeg_xg : n < 3 * (VG.card + Vyr.card + Vyb.card + Vx.card))
    (hdeg_yr : n < 3 * (VR.card + Vxb.card + Vxg.card + Vy.card))
    (hdeg_yb : n < 3 * (VB.card + Vxr.card + Vxg.card + Vy.card))
    (hdeg_yg : n < 3 * (VG.card + Vxr.card + Vxb.card + Vy.card))
    (hVB_big : 5 * n < 48 * VB.card) :
    HasSparseHalf G := by
  classical
  subst hVR hVB hVG hVxr hVxb hVxg hVyr hVyb hVyg hVx hVy
  set VR := Finset.univ.filter (fun u => ∃ j, f u = .red j)
  set VB := Finset.univ.filter (fun u => ∃ k, f u = .blue k)
  set VG := Finset.univ.filter (fun u => ∃ l, f u = .green l)
  set Vxr := Finset.univ.filter (fun u => f u = .cycleX .red)
  set Vxb := Finset.univ.filter (fun u => f u = .cycleX .blue)
  set Vxg := Finset.univ.filter (fun u => f u = .cycleX .green)
  set Vyr := Finset.univ.filter (fun u => f u = .cycleY .red)
  set Vyb := Finset.univ.filter (fun u => f u = .cycleY .blue)
  set Vyg := Finset.univ.filter (fun u => f u = .cycleY .green)
  set Vx := Finset.univ.filter (fun u => f u = .apexX)
  set Vy := Finset.univ.filter (fun u => f u = .apexY)
  set VΓ := VR ∪ VB ∪ VG
  have hi_pos : 0 < i := lt_of_lt_of_le (by decide) hi
  have hi_sub_lt : i - 1 < i := Nat.sub_lt hi_pos Nat.one_pos
  have hi_sub_pos : 0 < i - 1 := Nat.sub_pos_of_lt hi
  have hi_sub_ne : i - 1 ≠ 0 := Nat.ne_of_gt hi_sub_pos
  have hedge_RG : 2 * n < 3 * (VΓ.card + (Vxr.card + Vyg.card + Vxg.card + Vyr.card)) := by
    apply vega_edge_sum_bound hblow hdeg (.red ⟨i - 1, hi_sub_lt⟩) (.green ⟨0, hi_sub_pos⟩)
      (Or.inr hi_sub_ne) trivial VΓ Vxr Vyg Vxg Vyr
    · intro w h1 h2
      cases hfw : f w with
      | red j => rw [hfw] at h1; simp [VegaForward] at h1
      | blue k => rw [hfw] at h1 h2; simp [VegaForward] at h1 h2; linarith only [h1, h2, hi]
      | green l => rw [hfw] at h2; simp [VegaForward] at h2
      | cycleX c => rw [hfw] at h1 h2; cases c <;> simp [VegaForward] at h1 h2
      | cycleY c => rw [hfw] at h1 h2; cases c <;> simp [VegaForward] at h1 h2
      | apexX => rw [hfw] at h1; simp [VegaForward] at h1
      | apexY => rw [hfw] at h1; simp [VegaForward] at h1
    · intro w h1
      simp only [VΓ, VR, VB, VG, Vxr, Vyg, Vxg, Vyr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hfw : f w with
      | red j => exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
      | blue k => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
      | green l => exact Or.inl (Or.inr ⟨l, rfl⟩)
      | cycleX c => rw [hfw] at h1; cases c <;> simp [VegaForward] at h1 ⊢
      | cycleY c => rw [hfw] at h1; cases c <;> simp [VegaForward] at h1 ⊢
      | apexX => rw [hfw] at h1; simp [VegaForward] at h1
      | apexY => rw [hfw] at h1; simp [VegaForward] at h1
    · intro w h2
      simp only [VΓ, VR, VB, VG, Vxr, Vyg, Vxg, Vyr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hfw : f w with
      | red j => exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
      | blue k => exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
      | green l => exact Or.inl (Or.inr ⟨l, rfl⟩)
      | cycleX c => rw [hfw] at h2; cases c <;> simp [VegaForward] at h2 ⊢
      | cycleY c => rw [hfw] at h2; cases c <;> simp [VegaForward] at h2 ⊢
      | apexX => rw [hfw] at h2; simp [VegaForward] at h2
      | apexY => rw [hfw] at h2; simp [VegaForward] at h2
  apply prop44_sparse_half G VB Vxr Vyg Vxg Vyr Vx Vy
  · rw [Finset.disjoint_left]; intro u hu hv
    simp only [VB, Vxr, Vyg, Vxg, Vyr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨_, h1⟩; rcases hv with ((h2 | h2) | h2) | h2 <;> (rw [h1] at h2; cases h2)
  · rw [Finset.disjoint_left]; intro u hu hv
    simp only [VB, Vxr, Vyg, Vxg, Vyr, Vx, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hv with h2 | h2 <;> rcases hu with ⟨_, h1⟩ | (((h1 | h1) | h1) | h1) <;> (rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · have d1 : Disjoint Vxr Vyg := Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
    have d2 : Disjoint (Vxr ∪ Vyg) Vxg := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    have d3 : Disjoint (Vxr ∪ Vyg ∪ Vxg) Vyr := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
         Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩,
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  · intro u hu v hv hadj
    rw [hblow.2.2] at hadj
    simp only [VB, Vxr, Vyg, Vxg, Vyr, Vx, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨_, h1⟩
    rcases hv with (⟨_, h2⟩ | (((h2 | h2) | h2) | h2)) | (h2 | h2) <;>
      (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this)
  · intro u hu v hv hadj
    rw [hblow.2.2] at hadj
    simp only [Vxr, Vyg, Vxg, Vyr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    rcases hu with ((h1 | h1) | h1) | h1 <;> rcases hv with ((h2 | h2) | h2) | h2 <;>
      (have := hadj.2.2; rw [h1, h2] at this; simp [VegaForward] at this; try simp [h1, h2])
  · intro Sx hSx Sy hSy
    exact vega_cycle_cov hblow .red .green Sx hSx Sy hSy
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · exact Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
  · have hsum1 : 2 * n < 3 * (2 * VB.card + (Vxr.card + Vyg.card + Vxg.card + Vyr.card) + (Vx.card + Vy.card)) := by
      linarith only [hdeg_xb, hdeg_yb]
    have hsum2 : n < 3 * (Vxr.card + Vyg.card + Vxg.card + Vyr.card + Vx.card + Vy.card) := by
      linarith only [hedge_RG, hVΓ_upper]
    have hhalf : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    linarith only [hsum1, hsum2, hhalf]
  · have hsum1 : 2 * n < 3 * (2 * VB.card + (Vxr.card + Vyg.card + Vxg.card + Vyr.card) + (Vx.card + Vy.card)) := by
      linarith only [hdeg_xb, hdeg_yb]
    have h1 : 3 * (VB.card + Vxr.card + Vyg.card) < n := by
      linarith only [hdeg_yr, hdeg_xg, htotal_card]
    have h2 : 3 * (VB.card + Vxg.card + Vyr.card) < n := by
      linarith only [hdeg_yg, hdeg_xr, htotal_card]
    have hhalf : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    rcases hcenter with ⟨hdR, h15⟩ | ⟨_, h18⟩
    · have hdeg_r0 : n < 3 * (VB.card + Vxr.card + Vyr.card) := by
        have hcard : (VB ∪ Vxr ∪ Vyr).card = VB.card + Vxr.card + Vyr.card := by
          have d1 : Disjoint VB Vxr := Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2)
          have d2 : Disjoint (VB ∪ Vxr) Vyr := Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2),
             Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
          rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
        rw [← hcard]
        apply vega_deg_of_allowed hblow hdeg (.red ⟨0, hi_pos⟩) (VB ∪ Vxr ∪ Vyr) (Or.inl hdR)
        intro w
        simp only [VB, Vxr, Vyr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hfw : f w with
        | blue k => simp only [VegaForward]; exact ⟨fun _ => Or.inl (Nat.zero_le _), fun _ => Or.inl (Or.inl ⟨k, rfl⟩)⟩
        | green l => simp only [VegaForward]; exact ⟨(fun h => by rcases h with (⟨_, h'⟩ | h') | h' <;> cases h'), (fun h => by rcases h with h | h; exact False.elim h; exact absurd h (Nat.not_lt_zero _))⟩
        | cycleX c => cases c <;> simp [VegaForward]
        | cycleY c => cases c <;> simp [VegaForward]
        | _ => simp [VegaForward]
      left
      have hxr_ge : Vxg.card ≤ Vxr.card := by linarith only [hdeg_r0, hdeg_yb, htotal_card, hdeg_xr, hdeg_yg]
      have hyr_ge : Vyg.card ≤ Vyr.card := by linarith only [hdeg_r0, hdeg_xb, htotal_card, hdeg_yr, hdeg_xg]
      refine ⟨hxr_ge, hyr_ge, ?_, ?_⟩
      · linarith only [hVB_big]
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hVB_big hedge_RG h1 h2 hdeg_r0 hxr_ge hyr_ge
        omega
    · right
      refine ⟨by linarith only [hVB_big], ?_, ?_, ?_⟩
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hVB_big hedge_RG h1 h2
        omega
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hVB_big hedge_RG h2 hhalf
        omega
      · clear hblow hdeg hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hVB_big hedge_RG h1 hhalf
        omega

private lemma vega_cycle_degs {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (dY dR : Bool) (f : Fin n → VegaVertex i) (hblow : VegaBlowup G dY dR f)
    (hdeg : OneThirdMinimumDegree G) :
    let VR := Finset.univ.filter (fun u => ∃ j, f u = .red j)
    let VB := Finset.univ.filter (fun u => ∃ k, f u = .blue k)
    let VG := Finset.univ.filter (fun u => ∃ l, f u = .green l)
    let Vxr := Finset.univ.filter (fun u => f u = .cycleX .red)
    let Vxb := Finset.univ.filter (fun u => f u = .cycleX .blue)
    let Vxg := Finset.univ.filter (fun u => f u = .cycleX .green)
    let Vyr := Finset.univ.filter (fun u => f u = .cycleY .red)
    let Vyb := Finset.univ.filter (fun u => f u = .cycleY .blue)
    let Vyg := Finset.univ.filter (fun u => f u = .cycleY .green)
    let Vx := Finset.univ.filter (fun u => f u = .apexX)
    let Vy := Finset.univ.filter (fun u => f u = .apexY)
    (n < 3 * (Vxr.card + Vxb.card + Vxg.card + Vy.card)) ∧
    (n < 3 * (VR.card + Vyb.card + Vyg.card + Vx.card)) ∧
    (n < 3 * (VB.card + Vyr.card + Vyg.card + Vx.card)) ∧
    (n < 3 * (VG.card + Vyr.card + Vyb.card + Vx.card)) ∧
    (n < 3 * (VR.card + Vxb.card + Vxg.card + Vy.card)) ∧
    (n < 3 * (VB.card + Vxr.card + Vxg.card + Vy.card)) ∧
    (n < 3 * (VG.card + Vxr.card + Vxb.card + Vy.card)) ∧
    (n < 3 * (VR.card + Vxb.card + Vyb.card)) := by
  classical
  intro VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy
  have c4 : ∀ A B C D : Finset (Fin n),
      Disjoint A B → Disjoint A C → Disjoint B C → Disjoint A D → Disjoint B D → Disjoint C D →
      (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
    intro A B C D hab hac hbc had hbd hcd
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨had, hbd⟩, hcd⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
        Finset.card_union_of_disjoint hab]
  have c3 : ∀ A B C : Finset (Fin n),
      Disjoint A B → Disjoint A C → Disjoint B C →
      (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    intro A B C hab hac hbc
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
        Finset.card_union_of_disjoint hab]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← c4 Vxr Vxb Vxg Vy
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg .apexX (Vxr ∪ Vxb ∪ Vxg ∪ Vy) trivial
    intro w; simp only [Vxr, Vxb, Vxg, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | cycleX c => cases c <;> simp [VegaForward] | apexY => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VR Vyb Vyg Vx
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleX .red) (VR ∪ Vyb ∪ Vyg ∪ Vx) trivial
    intro w; simp only [VR, Vyb, Vyg, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | red j => simp [VegaForward] | cycleY c => cases c <;> simp [VegaForward] | apexX => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VB Vyr Vyg Vx
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleX .blue) (VB ∪ Vyr ∪ Vyg ∪ Vx) trivial
    intro w; simp only [VB, Vyr, Vyg, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | blue k => simp [VegaForward] | cycleY c => cases c <;> simp [VegaForward] | apexX => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VG Vyr Vyb Vx
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleX .green) (VG ∪ Vyr ∪ Vyb ∪ Vx) trivial
    intro w; simp only [VG, Vyr, Vyb, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | green l => simp [VegaForward] | cycleY c => cases c <;> simp [VegaForward] | apexX => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VR Vxb Vxg Vy
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleY .red) (VR ∪ Vxb ∪ Vxg ∪ Vy) trivial
    intro w; simp only [VR, Vxb, Vxg, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | red j => simp [VegaForward] | cycleX c => cases c <;> simp [VegaForward] | apexY => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VB Vxr Vxg Vy
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleY .blue) (VB ∪ Vxr ∪ Vxg ∪ Vy) trivial
    intro w; simp only [VB, Vxr, Vxg, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | blue k => simp [VegaForward] | cycleX c => cases c <;> simp [VegaForward] | apexY => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c4 VG Vxr Vxb Vy
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.cycleY .green) (VG ∪ Vxr ∪ Vxb ∪ Vy) trivial
    intro w; simp only [VG, Vxr, Vxb, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with | green l => simp [VegaForward] | cycleX c => cases c <;> simp [VegaForward] | apexY => simp [VegaForward] | _ => simp [VegaForward]
  · rw [← c3 VR Vxb Vyb
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ h2; rw [h1] at h2; cases h2))
      (Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2))]
    apply vega_deg_of_allowed hblow hdeg (.blue ⟨i - 1, by omega⟩) (VR ∪ Vxb ∪ Vyb) trivial
    intro w; simp only [VR, Vxb, Vyb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfw : f w with
    | red j => simp only [VegaForward]; exact ⟨(fun _ => Or.inr (by have := j.isLt; omega)), (fun _ => Or.inl (Or.inl ⟨j, rfl⟩))⟩
    | green l => simp only [VegaForward]; exact ⟨(fun h => by rcases h with (⟨_, h'⟩ | h') | h' <;> cases h'), (fun h => by rcases h with h | h; exact absurd h (Nat.not_le.mpr l.isLt); exact False.elim h)⟩
    | cycleX c => cases c <;> simp [VegaForward]
    | cycleY c => cases c <;> simp [VegaForward]
    | _ => simp [VegaForward]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G i hi dY dR f hblow hdeg hcenter
  let VR : Finset (Fin n) := Finset.univ.filter (fun u => ∃ j, f u = .red j)
  let VB : Finset (Fin n) := Finset.univ.filter (fun u => ∃ k, f u = .blue k)
  let VG : Finset (Fin n) := Finset.univ.filter (fun u => ∃ l, f u = .green l)
  let Vxr : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleX .red)
  let Vxb : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleX .blue)
  let Vxg : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleX .green)
  let Vyr : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleY .red)
  let Vyb : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleY .blue)
  let Vyg : Finset (Fin n) := Finset.univ.filter (fun u => f u = .cycleY .green)
  let Vx : Finset (Fin n) := Finset.univ.filter (fun u => f u = .apexX)
  let Vy : Finset (Fin n) := Finset.univ.filter (fun u => f u = .apexY)
  let VΓ : Finset (Fin n) := VR ∪ VB ∪ VG
  let Nx : Finset (Fin n) := Vxr ∪ Vxb ∪ Vxg ∪ Vy
  let Ny : Finset (Fin n) := Vyr ∪ Vyb ∪ Vyg ∪ Vx
  have hVx_eq : VegaClassSize f .apexX = Vx.card := by
    unfold VegaClassSize
    have : {u : Fin n | f u = .apexX} = (↑Vx : Set (Fin n)) := by ext u; simp [Vx]
    rw [this, Set.ncard_coe_finset]
  have hVy_eq : VegaClassSize f .apexY = Vy.card := by
    unfold VegaClassSize
    have : {u : Fin n | f u = .apexY} = (↑Vy : Set (Fin n)) := by ext u; simp [Vy]
    rw [this, Set.ncard_coe_finset]
  rw [hVx_eq, hVy_eq] at hcenter
  have hVΓ_card : VΓ.card = VR.card + VB.card + VG.card := by
    have d1 : Disjoint VR VB := Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; cases h2)
    have d2 : Disjoint (VR ∪ VB) VG := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; cases h2),
       Finset.disjoint_filter.mpr (by rintro u _ ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; cases h2)⟩
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  have hNx_card : Nx.card = Vxr.card + Vxb.card + Vxg.card + Vy.card := by
    have d1 : Disjoint Vxr Vxb := Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
    have d2 : Disjoint (Vxr ∪ Vxb) Vxg := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    have d3 : Disjoint (Vxr ∪ Vxb ∪ Vxg) Vy := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
         Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩,
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  have hNy_card : Ny.card = Vyr.card + Vyb.card + Vyg.card + Vx.card := by
    have d1 : Disjoint Vyr Vyb := Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)
    have d2 : Disjoint (Vyr ∪ Vyb) Vyg := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    have d3 : Disjoint (Vyr ∪ Vyb ∪ Vyg) Vx := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2),
         Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩,
       Finset.disjoint_filter.mpr (by intro u _ h1 h2; rw [h1] at h2; cases h2)⟩
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  have hdisj_Nx_VΓ : Disjoint Nx VΓ := by
    rw [Finset.disjoint_left]; intro u hu hv
    simp only [Nx, VΓ, VR, VB, VG, Vxr, Vxb, Vxg, Vy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ((h | h) | h) | h <;> rcases hv with (⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h'⟩ <;> (rw [h] at h'; cases h')
  have hdisj_Ny_VΓ : Disjoint Ny VΓ := by
    rw [Finset.disjoint_left]; intro u hu hv
    simp only [Ny, VΓ, VR, VB, VG, Vyr, Vyb, Vyg, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ((h | h) | h) | h <;> rcases hv with (⟨_, h'⟩ | ⟨_, h'⟩) | ⟨_, h'⟩ <;> (rw [h] at h'; cases h')
  have hdisj_Nx_Ny : Disjoint Nx Ny := by
    rw [Finset.disjoint_left]; intro u hu hv
    simp only [Nx, Ny, Vxr, Vxb, Vxg, Vy, Vyr, Vyb, Vyg, Vx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hu with ((h | h) | h) | h <;> rcases hv with ((h' | h') | h') | h' <;> (rw [h] at h'; cases h')
  have htotal_n : VΓ.card + Nx.card + Ny.card = n := by
    have huniv : VΓ ∪ Nx ∪ Ny = Finset.univ := by
      ext u; simp only [Finset.mem_univ, iff_true]
      cases hfu : f u with
      | red j => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, j, hfu⟩))))
      | blue k => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, k, hfu⟩))))
      | green l => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, l, hfu⟩)))
      | cycleX c => cases c with
        | red => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)))))
        | blue => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)))))
        | green => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))))
      | cycleY c => cases c with
        | red => exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))))
        | blue => exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))))
        | green => exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)))
      | apexX => exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
      | apexY => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)))
    have d1 : Disjoint VΓ Nx := hdisj_Nx_VΓ.symm
    have d2 : Disjoint (VΓ ∪ Nx) Ny := Finset.disjoint_union_left.mpr ⟨hdisj_Ny_VΓ.symm, hdisj_Nx_Ny⟩
    calc VΓ.card + Nx.card + Ny.card = (VΓ ∪ Nx).card + Ny.card := by rw [Finset.card_union_of_disjoint d1]
      _ = (VΓ ∪ Nx ∪ Ny).card := by rw [Finset.card_union_of_disjoint d2]
      _ = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hdeg_aX, hdeg_xr, hdeg_xb, hdeg_xg, hdeg_yr, hdeg_yb, hdeg_yg, hdeg_blast⟩ :=
    vega_cycle_degs hi G dY dR f hblow hdeg
  by_cases hsmall : 48 * VR.card ≤ 5 * n ∧ 48 * VB.card ≤ 5 * n ∧ 48 * VG.card ≤ 5 * n
  · exact vega_case1_small hi G dY dR f hblow VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hdisj_Nx_VΓ hdisj_Ny_VΓ hVΓ_card hNx_card hNy_card htotal_n
      hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg hsmall
  · have htotal_card : VR.card + VB.card + VG.card + (Vxr.card + Vxb.card + Vxg.card + Vy.card) +
        (Vyr.card + Vyb.card + Vyg.card + Vx.card) = n := by
      linarith only [htotal_n, hVΓ_card, hNx_card, hNy_card]
    have hVΓ_upper : 3 * VΓ.card ≤ n + 3 * (Vx.card + Vy.card) := by
      linarith only [hdeg_xr, hdeg_xb, hdeg_xg, hdeg_aX, htotal_n, hVΓ_card, hNx_card, hNy_card]
    have hVG_lt_VB : VG.card < VB.card := by
      linarith only [hdeg_blast, hdeg_xb, hdeg_yb, htotal_card]
    have hbigRB : 5 * n < 48 * VR.card ∨ 5 * n < 48 * VB.card := by
      by_cases h1 : 5 * n < 48 * VR.card
      · exact Or.inl h1
      · by_cases h2 : 5 * n < 48 * VB.card
        · exact Or.inr h2
        · exfalso
          exact hsmall ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, by linarith only [Nat.le_of_not_lt h2, hVG_lt_VB]⟩
    rcases hbigRB with hVR_big | hVB_big
    · exact vega_case2_VR hi G dY dR f hblow hdeg VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcenter hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg
        hdeg_blast hVR_big
    · exact vega_case2_VB hi G dY dR f hblow hdeg VR VB VG Vxr Vxb Vxg Vyr Vyb Vyg Vx Vy
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcenter hVΓ_card htotal_card hVΓ_upper hdeg_xr hdeg_xb hdeg_xg hdeg_yr hdeg_yb hdeg_yg
        hVB_big
