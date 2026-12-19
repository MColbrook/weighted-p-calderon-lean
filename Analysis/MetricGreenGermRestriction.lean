module

public import MetricKernelSourceSmooth

/-! A genuine local metric Green germ restricts to every smaller open set.
The actual compact test support, including support of its true Laplacian,
proves equality of the two pole integrals. No boundary condition or new
Green-kernel certificate is imposed on the smaller regular component.
Reuses pinned BSD-3-Clause OpenAICalderon GreenWeak support calculus and
Mathlib compact local integrability. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem greenGerm_restrict_open
    {U V : Set Y} (hV : IsOpen V) (hVU : V ⊆ U)
    {g : CalderonN.MetricField (m+1)} {G : Y × Y → ℝ}
    (hG : CalderonN.GreenGerm U g G) : CalderonN.GreenGerm V g G := by
  have hoff : CalderonN.OffDiagonal V ⊆ CalderonN.OffDiagonal U :=
    fun q hq => ⟨hVU hq.1,hVU hq.2.1,hq.2.2⟩
  refine ⟨hG.1.mono hoff,fun q hq => hG.2.1 q (hoff hq),?_⟩
  intro y hy
  refine ⟨?_,?_⟩
  · apply (locallyIntegrableOn_iff hV.isLocallyClosed).mpr
    intro K hKV hK
    exact (hG.2.2 y (hVU hy)).1.integrableOn_compact_subset
      (hKV.trans hVU) hK
  · intro f hf hfc hfv
    have hz (x : Y) (hx : x ∉ V) : CalderonN.laplace g f x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hfv (CalderonN.tsupport_laplace_subset g f ht)))
    let H : Y → ℝ := fun x => G (x,y) * (-CalderonN.laplace g f x) *
      Real.sqrt (g x).det
    have hVfull : (∫ x in V, H x) = ∫ x, H x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      dsimp only [H]
      rw [hz x hx,neg_zero,mul_zero,zero_mul]
    have hUfull : (∫ x in U, H x) = ∫ x, H x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      dsimp only [H]
      rw [hz x (fun hv => hx (hVU hv)),neg_zero,mul_zero,zero_mul]
    exact (hVfull.trans hUfull.symm).trans
      ((hG.2.2 y (hVU hy)).2 f hf hfc (hfv.trans hVU))

end WeightedCalderon.GreenSource
end
