module
public import FullHolderMatrixKernelFirstJetReduction
public import FullHolderFirstJetNativeMatrixKernel
public import FullHolderClosedJetUniqueness
/-! Actual uniformly elliptic native W1-infinity coefficients make the original
full zero-frontier Holder matrix divergence injective. The native energy proof
and the entire full2 reduction are opaque, checked parents; this wrapper adds
no H10/full2 combined realization or supplied kernel certificate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem holderZeroMatrixDivergenceCLM_injective
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω]
    (r : EuclideanSpace ℝ (Fin (m+1)) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin (m+1)))=x) (a : ℝ)
    (Ar dAr : Fin (m+1) → Fin (m+1) → HolderScalar (closure Ω) a)
    (A : Fin (m+1) → Fin (m+1) → WkpSpaceOn (m+1) 1 ∞ Ω)
    (hA : ∀ i j,(wkpBaseCoordinateCLM (A i j) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω]
      fun x => holderScalarValue (closure Ω) (Ar i j) (r x))
    (hdA : ∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) i) (A i j) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) Ω]
      fun x => holderScalarValue (closure Ω) (dAr i j) (r x))
    {alphaElliptic : ℝ}
    (hUE : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) alphaElliptic) :
    Function.Injective
      (holderZeroMatrixDivergenceCLM (closure Ω) (m+1) r Ω hΩ.isOpen a
        {x : closure Ω | (x : EuclideanSpace ℝ (Fin (m+1)))∈frontier Ω}
        Ar dAr) := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  exact holderZeroMatrixDivergenceCLM_injective_of_first_jet_scalar_kernel
    (closure Ω) (m+1) r Ω hΩ.isOpen a
    {x : closure Ω | (x : EuclideanSpace ℝ (Fin (m+1)))∈frontier Ω}
    Ar dAr (domainMeasure (m+1) Ω)
    (fun f g hfg => fullHolder2_eq_of_closed_scalar_values
      (n := m+1) (U := Ω) (hU := hΩ) r hR a f g hfg)
    (fun f rows hRows hZero hDiv =>
      fullHolder1_closed_scalar_zero_of_native_matrix_divergence_zero
        (m := m) (Ω := Ω) (hΩ := hΩ) r hR a f rows hRows
        Ar dAr A hA hdA hUE (fun x hx => hZero x hx) hDiv)

end WeightedCalderon.HolderBanach
end
