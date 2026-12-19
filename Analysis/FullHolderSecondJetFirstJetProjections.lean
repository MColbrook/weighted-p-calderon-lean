module
public import FullHolderCoordinateJetReadings
/-! Opaque first-jet projections are built in the light coordinate context.
The scalar/gradient readouts are literal equalities. This keeps native PDE
instance synthesis away from the full closed Holder graph constructors. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 18000
universe u

def fullHolder2FirstJetProjection
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) : FullHolder1 X n r Ω hΩ a :=
  ⟨(f.val.1,f.val.2.1),f.property.1⟩

theorem fullHolder2FirstJetProjection_scalar
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) :
    (fullHolder2FirstJetProjection X n r Ω hΩ a f).val.1=f.val.1 := rfl

theorem fullHolder2FirstJetProjection_gradient
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) :
    (fullHolder2FirstJetProjection X n r Ω hΩ a f).val.2=f.val.2.1 := rfl

def fullHolder2RowFirstJetProjection
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) (j : Fin n) :
    FullHolder1 X n r Ω hΩ a :=
  ⟨(f.val.2.1 j,f.val.2.2 j),ClosedSubmodule.mem_iInf.mp f.property.2 j⟩

theorem fullHolder2RowFirstJetProjection_scalar
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) (j : Fin n) :
    (fullHolder2RowFirstJetProjection X n r Ω hΩ a f j).val.1=f.val.2.1 j := rfl

theorem fullHolder2RowFirstJetProjection_gradient
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ)
    (f : FullHolder2 X n r Ω hΩ a) (j : Fin n) :
    (fullHolder2RowFirstJetProjection X n r Ω hΩ a f j).val.2=f.val.2.2 j := rfl

end WeightedCalderon.HolderBanach
end
