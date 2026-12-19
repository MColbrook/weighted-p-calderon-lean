module
public import ActualLocalLinearTangentialCommutator
public import ActualFullCommutatorHolderReading
public import ActualLocalLinearBoundaryCompactData

/-! Actual local linear tangential Schauder gain with the ORIGINAL scalar
and vector forcing. An H1 flux constructs its global scalar source and
proves its local identification; true first-jet Holder readings construct
the exact differentiated load. The actual boundary C1 theorem CONSTRUCTS
a C1 Holder scalar reading of the tangent derivative. No global-halfspace
PDE or regularity of that tangent unknown is input.
Codex AI; Root's local flux-source and independently reviewed C1 boundary
proofs, native product/trace and checked Holder calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_local_linear_tangential_boundary_C1


    (A : Fin (m+1) → Fin (m+1) → W^{1,∞}(HalfSpace.upper (m+1)))
    (F : Fin (m+1) → H¹(HalfSpace.upper (m+1)))
    (U : W^{2,2}(HalfSpace.upper (m+1)))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := (m+1)) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (Sroom : Set (EuclideanSpace ℝ (Fin (m+1)))) (hRoom : IsOpen Sroom)
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉Sroom → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+
          ⟪f,baseCoordCLM V⟫_ℝ)
    (k : Fin (m+1)) (hk : k≠PDE.Common.lastIndex (n := (m+1)))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (Da : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Df G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Ca Cf Cg β : ℝ≥0) (hβ : 0<β)
    (hDa : ∀ i j,HolderOnWith Ca β (Da i j) K)
    (hDf : ∀ i,HolderOnWith Cf β (Df i) K)
    (hG : ∀ j,HolderOnWith Cg β (G j) K)
    (hDaAE : ∀ i j,(wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] Da i j)
    (hDfAE : ∀ i,(wkpCoordinateCLM (singleDerivIndex (m+1) k) (F i) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] Df i)
    (hGAE : ∀ j,(wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (lowerOrderCLM (by omega : 1≤2) U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] G j)
    (hKS : K⊆Sroom)
    (q : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (Cq : ℝ≥0)
    (hq : HolderOnWith Cq β q K)
    (hqAE : (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] q)
    (hβ1 : β<1)
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0∈HalfSpace.boundary (m+1))
    {R : ℝ} (hR : 0<R) (hBall : nativeClosedUpperBall P0 (4*R)⊆K)
    (a : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (CA : ℝ≥0) (hAHolder : ∀ i j,HolderOnWith CA β (a i j) K)
    (hPos : ∀ y∈K,Matrix.PosDef (fun i j => a i j y))
    (hArep : ∀ i j,(wkpBaseCoordinateCLM (A i j) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] a i j) :
    ∃ (T : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
      (r : ℝ) (η C : ℝ≥0) (θ : EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      (T : H¹(HalfSpace.upper (m+1)))=partialDerivCLM k U ∧
      0<r ∧ r≤R/4096 ∧ 0<η ∧ η<1 ∧
      ContDiff ℝ 1 θ ∧ HolderWith C η (fderiv ℝ θ) ∧
      (∀ x∈HalfSpace.boundary (m+1)∩Metric.closedBall P0 r,θ x=0) ∧
      θ =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩Metric.ball P0 r)]
        wkpBaseCoordinateCLM (partialDerivCLM k U) := by
  obtain ⟨fbar,hbar,hbarAE,T,hT,S,hS,hEq⟩ :=
    exists_actual_local_linear_tangential_commutator
      A F U hTrace Sroom hRoom f hWeak k hk
  have hμ : domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)≤
      domainMeasure (m+1) (HalfSpace.upper (m+1)∩Sroom) :=
    domainMeasure_le (fun x hx => ⟨hx.1,hKS hx.2⟩)
  have hbarK : (fbar : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩K)] q :=
    (hbarAE.filter_mono (ae_mono hμ)).trans hqAE
  obtain ⟨CS,hRead,hSH⟩ := exists_actual_full_commutator_holder_reading K hK k
    (fun i j => wkpCoordinateCLM (singleDerivIndex (m+1) k) (A i j))
    (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) k) (F i))
    (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (lowerOrderCLM (by omega : 1≤2) U)) S fbar hS
    Da Df G q Ca Cf Cg Cq β hβ hDa hDf hG hq hDaAE hDfAE hGAE hbarK
  obtain ⟨r,η,C,θ,Grad,hr,hrR,hη,hη1,hθ,hθH,hFace,hθAE,hGrad,hDer⟩ :=
    exists_actual_local_linear_boundary_C1_of_compact_posDef P0 hP0 hR K hK hBall
      hβ hβ1 a hAHolder hPos (fun i j => wkpBaseCoordinateCLM (A i j))
      hArep T S (fun i x => Df i x-∑ j,Da i j x*G j x-(if i=k then q x else 0))
      hRead hSH (fun V _ => hEq V)
  refine ⟨T,r,η,C,θ,hT,hr,hrR,hη,hη1,hθ,hθH,hFace,?_⟩
  rw [←hT]
  exact hθAE

end WeightedCalderon.CriticalRegularity
