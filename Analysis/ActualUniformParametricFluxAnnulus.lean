module
public import ActualUniformNoncriticalAffineSegments
public import ActualSmoothAnnularFluxModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! One annular flux germ for all bounded primitive parameters and the entire
closed state segment. The base Q is independent of the operator; no false
range assumption on phase-extended backgrounds is made. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (n+2))

theorem exists_actual_uniform_parametric_flux_annulus
    {P : Type} (p c B : ℝ) (hc : 0<c) (hB : 0≤B)
    (A : Set P) (J : P→E→L[ℝ]E) (Q : P→E)
    (hJ : ∀ q∈A,‖J q‖≤B)
    (hQ : ∀ q∈A,c≤‖Q q‖ ∧ ‖Q q‖≤B) :
    ∃ (g : E→E) (delta : ℝ),
      ContDiff ℝ ∞ g ∧ 0<delta ∧ delta≤1 ∧
      ∀ q∈A,∀ z : E,‖z‖≤2*delta → ∀ t∈Icc (0:ℝ) 1,
        c/2≤‖Q q+(J q).adjoint (t • z)‖ ∧
        ‖Q q+(J q).adjoint (t • z)‖≤3*B ∧
        g=ᶠ[𝓝 (Q q+(J q).adjoint (t • z))] flux p 1 := by
  obtain ⟨delta,hdelta,hdelta1,hRadius⟩ :=
    WeightedCalderon.exists_actual_uniform_noncritical_affine_segment_radius
      («E»:=E) (F:=E) c B hc hB
  obtain ⟨g,hg,hGerm⟩ :=
    WeightedCalderon.exists_actual_global_smooth_flux_annulus_model
      (n:=n+2) p (c/2) (3*B) (half_pos hc)
  refine ⟨g,delta,hg,hdelta,hdelta1,?_⟩
  intro q hq z hz t ht
  have hAdj : ‖(J q).adjoint‖≤B := by
    exact (ContinuousLinearMap.adjoint.norm_map (J q)).trans_le (hJ q hq)
  have hLow := hRadius (J q).adjoint hAdj (Q q) (hQ q hq).1 z hz t ht
  have htAbs : |t|≤1 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  have htz : ‖t • z‖≤2*delta := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right htAbs (norm_nonneg z)).trans
      (by simpa only [one_mul] using hz)
  have hPert : ‖(J q).adjoint (t • z)‖≤B*(2*delta) :=
    ((J q).adjoint.le_opNorm _).trans
      (mul_le_mul hAdj htz (norm_nonneg _) hB)
  have hUp : ‖Q q+(J q).adjoint (t • z)‖≤3*B := by
    calc
      _≤‖Q q‖+‖(J q).adjoint (t • z)‖ := norm_add_le _ _
      _≤B+B*(2*delta) := add_le_add (hQ q hq).2 hPert
      _=B+2*(B*delta) := by ring
      _≤B+2*B := by nlinarith [mul_le_mul_of_nonneg_left hdelta1 hB]
      _=3*B := by ring
  exact ⟨hLow,hUp,hGerm _ hLow hUp⟩

end WeightedCalderon.Profile
end
