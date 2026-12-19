module

public import NativeFirstVariableMetricTest
public import OffDiagonalNativeTensor
public import Proof.CalderonPatch.CompactSecondJet

/-! Independent statement definitions for manuscript Lemma 5.3.
The pole jet below is literally the value, gradient and symmetric Hessian of
G(x,z) at P. Its definition uses only joint off-diagonal smoothness.
It accepts no PDE, inverse, source-range or jet-continuity certificate.
Native product-test definitions and pinned BSD-3-Clause OpenAICalderon
compact-jet calculus, with Mathlib Apache-2.0 smooth composition, are reused.
Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace PalomarPaper
open Set TopologicalSpace
open scoped ContDiff Distributions

variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

/-- The actual original-coordinate pole-column second jet, independent of
the metric and of the distributional Green laws. -/
def localGreenPoleSecondJet
    (S : Opens Y) (G : Y × Y → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal (S : Set Y)))
    {U : Set Y} (hUS : U ⊆ (S : Set Y))
    (P : Y) (hPS : P ∈ (S : Set Y)) (hPU : P ∉ U) (z : U) :
    CalderonPatch.ScalarSecondJet (m+1) := by
  have hc : ContDiffOn ℝ ∞ (fun x : Y => G (x,(z : Y)))
      ((S : Set Y) \ {(z : Y)}) :=
    hG.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx =>
      ⟨hx.1,hUS z.property,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
  exact CalderonPatch.smoothSecondJet (S.isOpen.sdiff isClosed_singleton)
    (show P ∈ (S : Set Y) \ {(z : Y)} from
      ⟨hPS,fun he => hPU ((mem_singleton_iff.mp he) ▸ z.property)⟩)
    (fun x => G (x,(z : Y))) hc

end PalomarPaper
