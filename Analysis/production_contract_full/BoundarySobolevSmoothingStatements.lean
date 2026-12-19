module
public import production_contract_full.BoundaryIntegerSobolevVocabulary
public import production_contract_full.BoundaryKernelVocabulary
/-! Quantitative boundary smoothing on the SAME full rough carrier.
Negative integer spaces are the full strong duals of the literal full
positive weak-jet spaces. The minus-half estimate is stated by its
dual test norm on EVERY rough H12 function, with its actual atlas norm.
The one-sided response and the symmetric twice-localized response
remain separate. Every norm constant precedes ALL inputs. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
set_option autoImplicit false

def IsBoundaryH12Linear {m : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (D : SmoothBoundedDomain (m+1))
    (T : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→Y) : Prop :=
  (∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g → T (f+g)=T f+T g) ∧
  (∀ c : ℝ,∀ f,MemBoundaryH12 D f → T (c • f)=c • T f) ∧
  ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
    boundaryZeroExtension D f=ᵐ[boundarySurfaceMeasure D] boundaryZeroExtension D g →
    T f=T g

def boundaryH12L2Value {m : ℕ} (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1)))→ℝ)
    (hf : MemBoundaryH12 D f) : Lp ℝ 2 (boundarySurfaceMeasure D) :=
  hf.1.toLp (boundaryZeroExtension D f)

def HasOneSidedBoundaryHNResponse {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (eta : SmoothTest (⊤ : Opens (Space (m+1))))
    (Gamma0 : Set (Space (m+1))) : Prop :=
  ∀ N : ℕ,∃ (S : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→BoundaryHN D A N)
      (C : ℝ),
    0<C ∧ IsBoundaryH12Linear D S ∧
    (∀ f,MemBoundaryH12 D f → ‖S f‖≤C*boundaryH12AtlasNorm D A f) ∧
    ∀ f,MemBoundaryH12 D f →
      (∀ᵐ x ∂boundarySurfaceMeasure D,x∉Gamma0 → boundaryZeroExtension D f x=0) →
      ∀ g,MemBoundaryH12 D g →
        Integrable (fun x => boundaryHNBase D A N (S f) x*boundaryZeroExtension D g x)
          (boundarySurfaceMeasure D) ∧
        B f (cutoffBoundaryValue D eta.toFun g)-Bbar f (cutoffBoundaryValue D eta.toFun g)=
          ∫ x,boundaryHNBase D A N (S f) x*boundaryZeroExtension D g x
            ∂boundarySurfaceMeasure D

def HasLocalizedBoundarySobolevExtensions {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : SmoothBoundaryAtlas D)
    (B Bbar : (frontier (D.carrier : Set (Space (m+1)))→ℝ) →
      (frontier (D.carrier : Set (Space (m+1)))→ℝ) → ℝ)
    (eta : SmoothTest (⊤ : Opens (Space (m+1)))) : Prop :=
  (∀ N : ℕ,∃ (S : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→BoundaryHN D A N)
      (C : ℝ),
    0<C ∧ IsBoundaryH12Linear D S ∧
    (∀ g,MemBoundaryH12 D g → ‖S g‖≤C*boundaryH12AtlasNorm D A g) ∧
    (∀ (F : BoundaryHMinusN D A N) g,MemBoundaryH12 D g →
      |F (S g)|≤C*‖F‖*boundaryH12AtlasNorm D A g) ∧
    ∀ f g,∀ hf : MemBoundaryH12 D f,MemBoundaryH12 D g →
      boundaryL2ToHMinusN D A N (boundaryH12L2Value D f hf) (S g)=
        B (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)-
          Bbar (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)) ∧
  ∀ M : ℕ,∃ (T : BoundaryHMinusN D A M →L[ℝ] BoundaryHN D A M) (C : ℝ),
    0<C ∧ (∀ F,‖T F‖≤C*‖F‖) ∧
    ∀ f g,∀ hf : MemBoundaryH12 D f,MemBoundaryH12 D g →
      Integrable (fun x =>
        boundaryHNBase D A M (T (boundaryL2ToHMinusN D A M (boundaryH12L2Value D f hf))) x*
          boundaryZeroExtension D g x) (boundarySurfaceMeasure D) ∧
      B (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)-
        Bbar (cutoffBoundaryValue D eta.toFun f) (cutoffBoundaryValue D eta.toFun g)=
        ∫ x,boundaryHNBase D A M
          (T (boundaryL2ToHMinusN D A M (boundaryH12L2Value D f hf))) x*
          boundaryZeroExtension D g x ∂boundarySurfaceMeasure D

end PalomarPaper
end
