import OMAReductions.R_mo_441440_R1_H2_R1_H2_R1

-- At X = 600 a short sieve leaves 13 candidates in residue 1 mod 4.
-- The 20 explicit twin primes then give 3 * 13 ≤ 2 * 20.
def trial (p : ℕ) : Prop :=
  p % 4 = 1 ∧ 1 < p ∧
    ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19] : List ℕ),
     (p % d = 0 → p = d) ∧ ((p+2) % d = 0 → p+2 = d)

instance (p : ℕ) : Decidable (trial p) := by
  unfold trial
  infer_instance

theorem passes (p : ℕ) (hp : p.Prime) (hq : (p+2).Prime) (he : p%4=1) :
    trial p := by
  refine ⟨he, hp.one_lt, ?_⟩
  intro d hd
  have hne : d ≠ 1 := by
    intro h
    subst d
    simp at hd
  exact ⟨fun h => ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) |>.resolve_left hne).symm,
    fun h => ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) |>.resolve_left hne).symm⟩

def goodTwins : Finset ℕ :=
  {3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checkTwins : ∀ p ∈ goodTwins, p ≤ 600 ∧ p.Prime ∧ (p+2).Prime := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem countTrials : ((Finset.range 601).filter trial).card ≤ 13 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_441440_R1_H2_R1_H2_R1.H1 := by
  intro M _ h
  refine ⟨600, h, ?_⟩
  have hu : {p : ℕ | p ≤ 600 ∧ p.Prime ∧ (p+2).Prime ∧ p%4 = 1}.ncard ≤ 13 := by
    refine le_trans ?_ countTrials
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp.1),
      passes p hp.2.1 hp.2.2.1 hp.2.2.2⟩
  have hl : 20 ≤ {p : ℕ | p ≤ 600 ∧ p.Prime ∧ (p+2).Prime}.ncard := by
    have c : goodTwins.card = 20 := by decide +kernel
    rw [← c, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p hp => checkTwins p hp)
      ((Set.finite_le_nat 600).subset (fun _ h => h.1))
  omega
