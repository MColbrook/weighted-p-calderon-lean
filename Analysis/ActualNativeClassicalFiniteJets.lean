module
public import ActualNativeFiniteGraphLocality
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness
public import PDE.Spaces.Sobolev.Approximation.Density.ClassicalDerivatives

/-! Direct all-order classical identification for the actual native graph.
On an actual open room, a base reading by a genuine Ck function determines
EVERY weak derivative row, for arbitrary native exponent including infinity.
Classical integration by parts and weak derivative uniqueness prove the
rows; no higher native reading, compact extension or Lp bound is assumed.
Codex AI; PDEAtlas Team Apache-2.0 finite classical weak derivative,
restriction and uniqueness proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_native_classical_finite_jet_reading_on_open_room
    {n k : ℕ} {p : ENNReal} [Fact (1≤p)]
    {Ω S : Set (ℝ^n)} (hS : IsOpen S) (hSΩ : S⊆Ω)
    (U : W^{k,p}(Ω)) (f : ℝ^n→ℝ) (hf : ContDiff ℝ k f)
    (hBase : ∀ᵐ x ∂domainMeasure n Ω,
      x∈S → wkpBaseCoordinateCLM U x=f x) :
    ∀ α : DerivIndex n k,(wkpCoordinateCLM α U : ℝ^n→ℝ)
      =ᵐ[domainMeasure n S]
        fun x => PDE.iteratedPartialDeriv (n := n) α.toList f x := by
  let US : W^{k,p}(S) := restrictCLM hS.measurableSet hSΩ U
  have hBS : (wkpBaseCoordinateCLM US : ℝ^n→ℝ)=ᵐ[domainMeasure n S] f := by
    have hRead := restrictCLM_apply_ae hS.measurableSet hSΩ U (baseIndex n k)
    have hB := ae_restrict_of_ae_restrict_of_subset hSΩ hBase
    filter_upwards [hRead,hB,ae_restrict_mem hS.measurableSet] with x hr hb hx
    exact hr.trans (hb hx)
  intro α
  have hWU : HasWeakDerivativeOn (n := n) S α.toList
      (wkpBaseCoordinateCLM US) (wkpCoordinateCLM α US) := by
    exact US.property α
  have hWF : HasWeakDerivativeOn (n := n) S α.toList f
      (fun x => PDE.iteratedPartialDeriv (n := n) α.toList f x) :=
    hasWeakDerivativeOn_iteratedPartialDeriv_finite α.toList
      (hf.of_le (by exact_mod_cast α.toList_length_le))
  have hWF' : HasWeakDerivativeOn (n := n) S α.toList
      (wkpBaseCoordinateCLM US)
      (fun x => PDE.iteratedPartialDeriv (n := n) α.toList f x) :=
    (hasWeakDerivativeOn_congr_ae hBS (ae_eq_refl _)).mpr hWF
  have hJet := hWU.unique_ae hS hWF'
  have hRead := restrictCLM_apply_ae hS.measurableSet hSΩ U α
  exact hRead.symm.trans hJet

end WeightedCalderon.CriticalRegularity
