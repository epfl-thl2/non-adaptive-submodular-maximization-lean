import OneRound.Challenge
import OneRound.Algorithm.Polynomial
import OneRound.Hardness.LowerBound
import OneRound.Supremum

/-! # The exact expected approximation threshold -/

noncomputable section
namespace OneRound

theorem Efficient.arbitrary {r : ℝ} (h : Efficient r) : ArbitraryAccuracy r := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  intro ε hε n
  let m := ⌈1/ε⌉₊
  have hb : (1:ℝ)/ε ≤ (m:ℝ) := Nat.le_ceil _
  have hm : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hb
  have hle : (1:ℝ)/(m:ℝ) ≤ ε := (div_le_iff₀ hm).mpr (by linarith [(div_le_iff₀ hε).mp hb])
  obtain ⟨Q,i,B,hc,hg⟩ := hd n m (by exact_mod_cast hm)
  exact ⟨Q,i,B,hc,hg.weaken (sub_le_sub_left hle _)⟩

/-- The sharp constant for one-round nonnegative submodular maximization. -/
theorem tight_guarantee : TightGuarantee (2 * (Real.sqrt 39 - 6)) where
  algorithm := Batch.efficient.arbitrary
  polynomialQueries := Batch.achievable
  hardness := Hardness.hardness
  commonDistribution := Hardness.distributional
  supremum := exact_threshold Batch.achievable Hardness.hardness

end OneRound
