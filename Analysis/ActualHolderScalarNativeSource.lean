module
public import ActualClosedContinuousL2Reading
public import FullHolderOpenDomainLocality
public import ActualFlatScalarCommutatorHolder
/-! EVERY scalar of the full Holder target has a genuine global
continuous reading and actual L2 source class, retaining SAME
closed values and exponent. Its Holder constant is the true
algebra norm. Tietze, compact continuous L2 construction and the
full-carrier difference bound are reused with attribution.
No smooth source or extension certificate is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open MeasureTheory Set
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

theorem exists_actual_holderScalar_native_source
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω) (γ : ℝ≥0)
    (f : HolderScalar (closure Ω) (γ : ℝ)) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ)
      (F : SobolevSpace.GraphSpace.DerivLp n 2 Ω),
      Continuous g ∧
      (∀ x : closure Ω,g x=holderScalarValue (closure Ω) f x) ∧
      (F : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[SobolevSpace.domainMeasure n Ω] g ∧
      HolderOnWith ‖f‖₊ γ g (closure Ω) := by
  let fC : C(closure Ω,ℝ) :=
    ⟨holderScalarValue (closure Ω) f,f.val.1.continuous⟩
  obtain ⟨g,hg⟩ := fC.exists_restrict_eq isClosed_closure
  have hRead (x : closure Ω) : g x=holderScalarValue (closure Ω) f x :=
    congrArg (fun H : C(closure Ω,ℝ) => H x) hg
  obtain ⟨F,hF⟩ := exists_actual_L2_of_closed_continuous_reading
    hΩ hBound (g : EuclideanSpace ℝ (Fin n) → ℝ) g.continuous.continuousOn
  refine ⟨g,F,g.continuous,hRead,hF,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [hRead ⟨x,hx⟩,hRead ⟨y,hy⟩]
  change ‖holderScalarValue (closure Ω) f ⟨x,hx⟩-
      holderScalarValue (closure Ω) f ⟨y,hy⟩‖≤‖f‖*dist x y^(γ : ℝ)
  simpa only [] using! holderScalar_difference_bound (closure Ω) f ⟨x,hx⟩ ⟨y,hy⟩

end WeightedCalderon.HolderBanach
end
