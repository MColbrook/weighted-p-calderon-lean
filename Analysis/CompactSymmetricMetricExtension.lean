module
public import CompactHalfspaceAmbientExtension
public import CompactMetricInterfacePositivity
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
/-! One ambient smooth symmetric metric extension from the actual one-sided
smooth field near a compact boundary patch, with one positive transverse width.
All entry extensions use ONE parameter cutoff and ONE common neighborhood.
No extension, jet-support, or positive-width certificate is an input.
Reuse: the two local compact-halfspace assemblies, ultimately the pinned
OpenAICalderon BSD-3-Clause extension/tube theorems and Mathlib Apache-2.0.
New assembly: Codex AI; auxiliary to manuscript4.2/6.2. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Matrix CalderonN Metric
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_ambient_smooth_symmetric_metric_extension
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (K : Set P) (hK : IsCompact K)
    (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContDiffOn ℝ ∞ A (lowerHalfSpace P))
    (hSym : ∀ q ∈ lowerHalfSpace P,(A q).IsSymm)
    (hPos : ∀ p ∈ K,(A (p,0)).PosDef) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧
      ∃ B : P × ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ ∞ B ∧ (∀ q,(B q).IsSymm) ∧
      EqOn B A (W ×ˢ Iic 0) ∧
      ∃ r > 0,∀ p ∈ K,∀ t ∈ closedBall (0 : ℝ) r,(B (p,t)).PosDef := by
  classical
  obtain ⟨χ,hχ,hχc,W,hW,hKW,_hWU,hχone⟩ :=
    exists_contDiff_extension_near_compact (U := (univ : Set P))
      isOpen_univ hK (subset_univ K) (f := fun _ : P => (1 : ℝ)) contDiffOn_const
  have hentry (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun q => A q i j) (lowerHalfSpace P) :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  have hExt (i j : Fin n) := exists_smooth_extension_of_parameter_cutoff
    χ hχ hχc (fun q => A q i j) (hentry i j)
  choose F hF hFEq using hExt
  let B (q : P × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (F i j q+F j i q)/2
  have hB : ContDiff ℝ ∞ B :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      ((hF i j).add (hF j i)).div_const 2
  have hBSym (q : P × ℝ) : (B q).IsSymm := by
    apply Matrix.IsSymm.ext_iff.mpr
    intro i j
    dsimp only [B]
    ring
  have hBA : EqOn B A (W ×ˢ Iic 0) := by
    intro q hq
    have hqS : q ∈ lowerHalfSpace P := ⟨mem_univ _,hq.2⟩
    ext i j
    change (F i j q+F j i q)/2=A q i j
    rw [hFEq i j hqS,hFEq j i hqS]
    change (χ q.1*A q i j+χ q.1*A q j i)/2=A q i j
    rw [hχone hq.1,(hSym q hqS).apply i j]
    ring
  have hBPos (p : P) (hp : p ∈ K) : (B (p,0)).PosDef := by
    rw [hBA (show (p,(0 : ℝ)) ∈ W ×ˢ Iic 0 from ⟨hKW hp,le_rfl⟩)]
    exact hPos p hp
  obtain ⟨r,hr,hTube⟩ :=
    exists_uniform_positive_metric_tube K hK B hB.continuous hBSym hBPos
  exact ⟨W,hW,hKW,B,hB,hBSym,hBA,r,hr,hTube⟩

end WeightedCalderon.InterfaceGluing
