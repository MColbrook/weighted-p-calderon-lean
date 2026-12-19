module
public import FullHolderMatrixDivergenceClassicalReading
public import FullHolderScalarInteriorEquality
/-! A genuine native scalar weak equation and SAME scalar C2 jet
imply equality to the actual full Holder matrix operator target.
The compact C2 representative and pointwise PDE are constructed
from the actual jet and native weak law; the scalar source is not
differentiated. This lemma is an equation-identification step;
regularity and existence are discharged separately.
Codex AI; attributed finite weak-flux, true C2 realization
and closed scalar uniqueness parents are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.DistributionRegularity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 20000

theorem holderMatrixDivergenceCLM_eq_target_of_native_weak_source
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [A : Boundary.C1ExtensionAtlas n Ω]
    (hChart : ∀ i,ContDiff ℝ 2 (A.chart i))
    (hInv : ∀ i,ContDiff ℝ 2 (A.chart i).symm)
    (r : EuclideanSpace ℝ (Fin n) → closure Ω)
    (hR : ∀ x∈Ω,(r x : EuclideanSpace ℝ (Fin n))=x) (α : ℝ)
    (Ar dAr : Fin n → Fin n → HolderScalar (closure Ω) α)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j,ContDiff ℝ 1 (a i j))
    (hAr : ∀ (i j : Fin n) (x : closure Ω),
      holderScalarValue (closure Ω) (Ar i j) x=a i j x)
    (hDAr : ∀ (i j : Fin n) (x : closure Ω),
      holderScalarValue (closure Ω) (dAr i j) x=PDE.partialDeriv i (a i j) x)
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (hB : ∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] a i j)
    (target : HolderScalar (closure Ω) α)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Continuous g)
    (hTarget : ∀ x : closure Ω,g x=holderScalarValue (closure Ω) target x)
    (F0 : DerivLp n 2 Ω)
    (hF0 : (F0 : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] g)
    (u : H1SpaceOn n Ω) (hu : IsInteriorWeakDivergenceSolution B (-F0) u)
    (f : FullHolder2 (closure Ω) n r Ω A.isOpen α)
    (hScalar : (fun x => holderScalarValue (closure Ω) f.val.1 (r x))
      =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM u) :
    holderMatrixDivergenceCLM (closure Ω) n r Ω A.isOpen α Ar dAr f=target := by
  obtain ⟨w,hw,_hwCompact,hWValue,hWFirst,hWSecond⟩ :=
    fullHolder2_exists_actual_compact_C2_scalar hChart hInv r hR α f
  have hwae : w =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM u := by
    filter_upwards [hScalar,ae_restrict_mem A.isOpen.measurableSet] with x hx hxΩ
    have he := hWValue (r x)
    rw [hR x hxΩ] at he
    exact he.trans hx
  have hNeg : ((-F0 : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => -g x := by
    filter_upwards [Lp.coeFn_neg F0,hF0] with x hn hf
    exact hn.trans (congrArg Neg.neg hf)
  have hPoint := finite_matrix_weak_representative_classical_source
    Ω A.isOpen B a ha hB (-F0) u hu w (fun x => -g x) hw hwae
      hg.continuousOn.neg hNeg
  have hOperator := holderMatrixDivergenceCLM_value_eq_actual_Lop
    Ω A.isOpen r α Ar dAr a ha hAr hDAr f w hw hWFirst hWSecond
  apply holderScalar_eq_of_interior_reading Ω r hR α
  intro x hx
  have he := hOperator (r x)
  rw [hR x hx] at he
  have ht := hTarget (r x)
  rw [hR x hx] at ht
  have hp := hPoint x hx
  have hValue : CalderonN.Elliptic.Lop a w x=
      holderScalarValue (closure Ω) target (r x) := by
    linarith only [hp,ht]
  exact he.trans hValue

end WeightedCalderon.HolderBanach
end
