import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1

/-!
# Step H1 of reduction Erdos409.erdos_409.parts.ii.R1

An infinite backward preimage chain for `f = phi + 1`, rooted at a prime, has strictly
increasing terms; its range is an infinite subset of the preimage tree of that prime.
Credit: @Asuna-o
-/

namespace OMAStep_Erdos409_erdos_409_parts_ii_R1_H1

open scoped Nat

-- From phi(a(k+1)) + 1 = a(k), induction gives f^[k](a(k)) = a(0) for f = phi + 1.
private lemma iterate_eq (a : ℕ → ℕ) (h : ∀ k : ℕ, φ (a (k + 1)) + 1 = a k) :
    ∀ k : ℕ, (fun n => φ n + 1)^[k] (a k) = a 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, h k]
    exact ih

-- Every term is at least 2 and the chain is strictly increasing.
private lemma chain_props (a : ℕ → ℕ) (hprime : (a 0).Prime)
    (hlt : a 0 < a 1) (h : ∀ k : ℕ, φ (a (k + 1)) + 1 = a k) :
    ∀ k : ℕ, 2 ≤ a k ∧ a k < a (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨hprime.two_le, hlt⟩
  | succ k ih =>
    obtain ⟨hk2, hklt⟩ := ih
    have hk : φ (a (k + 1)) + 1 = a k := h k
    have hk1 : φ (a (k + 2)) + 1 = a (k + 1) := h (k + 1)
    have ha1 : 3 ≤ a (k + 1) := by omega
    -- a(k+2) > 1: otherwise phi(a(k+2)) <= 1, so a(k+1) <= 2, contradicting ha1.
    have ha2 : 1 < a (k + 2) := by
      by_contra hle
      have hsmall : φ (a (k + 2)) ≤ 1 := by
        have hor : a (k + 2) = 0 ∨ a (k + 2) = 1 := by omega
        rcases hor with h0 | h1
        · rw [h0, Nat.totient_zero]
          exact Nat.zero_le 1
        · rw [h1, Nat.totient_one]
      omega
    -- a(k+2) cannot be prime: that would force a(k+1) = a(k+2) and a k = a(k+1).
    have hnp : ¬ (a (k + 2)).Prime := by
      intro hp
      have ht : φ (a (k + 2)) = a (k + 2) - 1 := Nat.totient_prime hp
      have h1 : a (k + 1) = a (k + 2) := by
        rw [← hk1, ht]
        exact Nat.sub_add_cancel (by omega : 1 ≤ a (k + 2))
      have h2 : a k = a (k + 1) :=
        (hk.symm.trans (congrArg (· + 1) (congrArg φ h1))).trans hk1
      rw [← h2] at hklt
      exact Nat.lt_irrefl _ hklt
    -- composite and larger than 1: phi(a(k+2)) + 1 < a(k+2), i.e. a(k+1) < a(k+2).
    have hne : φ (a (k + 2)) ≠ a (k + 2) - 1 := by
      intro heq
      exact hnp ((Nat.totient_eq_iff_prime (by omega : 0 < a (k + 2))).1 heq)
    have hltot : a (k + 1) < a (k + 2) := by
      have hlt := Nat.totient_lt (a (k + 2)) ha2
      generalize hp2 : φ (a (k + 2)) = p at hk1 hne hlt
      generalize hx : a (k + 2) = x at hne hlt ha2
      generalize hy : a (k + 1) = y at hk1 ha1
      have hsub : x - 1 + 1 = x := Nat.sub_add_cancel (by omega : 1 ≤ x)
      omega
    exact ⟨by omega, hltot⟩

theorem leaf : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 := by
  intro hchain
  obtain ⟨a, ha0, hlt, h⟩ := hchain
  refine ⟨a 0, ha0, ?_⟩
  have hsm : StrictMono a :=
    strictMono_nat_of_lt_succ fun k => (chain_props a ha0 hlt h k).2
  have hinj : Function.Injective a := hsm.injective
  have hmem : ∀ k, a k ∈ {n : ℕ | ∃ i : ℕ, (φ · + 1)^[i] n = a 0} := by
    intro k
    refine ⟨k, ?_⟩
    exact iterate_eq a h k
  exact Set.infinite_of_injective_forall_mem hinj hmem

end OMAStep_Erdos409_erdos_409_parts_ii_R1_H1

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 :=
  OMAStep_Erdos409_erdos_409_parts_ii_R1_H1.leaf
