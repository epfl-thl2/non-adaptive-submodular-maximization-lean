import OneRound.Algorithm.Implementation

/-! # A single polynomial bound in ground-set size and inverse tolerance -/

noncomputable section
namespace OneRound.Batch

def Poly (f : ℕ → ℕ → ℕ) := ∃ k : ℕ, ∀ n m : ℕ, f n m ≤ (n+m+2)^k

namespace Poly
variable {f g : ℕ → ℕ → ℕ}

theorem size : Poly (fun n _ => n) := ⟨1,fun n m => by simp only [pow_one]; omega⟩
theorem accuracy : Poly (fun _ m => m) := ⟨1,fun n m => by simp only [pow_one]; omega⟩
theorem const (a : ℕ) : Poly (fun _ _ => a) :=
  ⟨a,fun n m => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem prod (h : Poly f) (h' : Poly g) : Poly (fun n m => f n m * g n m) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k+l,fun n m => by rw [pow_add]; exact Nat.mul_le_mul (hk n m) (hl n m)⟩

theorem power (h : Poly f) (a : ℕ) : Poly (fun n m => (f n m)^a) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*a,fun n m => by rw [pow_mul]; exact Nat.pow_le_pow_left (hk n m) a⟩

theorem plus (h : Poly f) (h' : Poly g) : Poly (fun n m => f n m + g n m) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨max k l + 1,?_⟩
  intro n m
  have hn : 0 < n+m+2 := by omega
  have a := (hk n m).trans (Nat.pow_le_pow_right hn (le_max_left k l))
  have b := (hl n m).trans (Nat.pow_le_pow_right hn (le_max_right k l))
  rw [pow_succ]
  apply (Nat.add_le_add a b).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

end Poly

theorem work_poly : Poly (fun n m => work n (pivots n m)) := by
  have h : Poly pivots :=
    ((Poly.const 100).prod ((Poly.size.plus (Poly.const 1)).power 2)).prod Poly.accuracy
  have one := Poly.const 1
  have two := Poly.const 2
  have samples := (h.power 2).power 2
  have levels := ((Poly.const 3).prod (two.prod h)).plus one
  have data := (samples.prod two).plus one
  have N := two.prod h
  have stage := (((Poly.const 3).prod N).plus one).prod
    ((two.prod data).plus (Poly.const 43))
  have cont := data.plus ((two.prod N).prod stage)
  have pp := (cont.plus (two.prod data)).plus (Poly.const 24)
  have score := (two.prod ((h.prod pp).plus two)).plus one
  have decode := (((two.prod (h.plus one)).plus one).power 2).prod
    ((score.plus (Poly.const 8)).plus two)
  have query := (((Poly.const 4).prod Poly.size).prod (h.power 4)).prod
    (((Poly.const 6).prod h).plus one)
  have seed := ((samples.prod levels).prod Poly.size).prod (Poly.const 8)
  exact ((seed.plus (query.prod (Poly.size.plus one))).plus h).plus
    (Poly.size.prod (decode.plus one))

theorem efficient : Efficient ratio := by
  obtain ⟨k,hk⟩ := work_poly
  refine ⟨k,?_⟩
  intro d m hm
  have hp := pivots_pos d hm
  refine ⟨_,inferInstance,implementation d hp,?_,?_⟩
  · obtain ⟨a,b,h1,h2,h3⟩ := implementation_cost d hp
    exact ⟨a,b,h1,h2,h3.trans (hk d m)⟩
  · rw [implements]
    have h := guarantee_all (Fin d) hm
    rw [Fintype.card_fin] at h
    exact h

end OneRound.Batch
