module
public import ActualSuperquadraticJoinedGreenGerm
public import ActualSuperquadraticCompactGreenDataAgreement
/-! Whole actual DATA constructs TWO genuine original joined Green germs
and proves their pointwise exterior agreement. Each side uses its actual
varying compact G/M/L/B source family. The exterior coefficient B and
enlarged physical geometry are genuinely shared. No global Q, Green
candidate, response equality, desired overlap equality or potential
smoothness certificate is supplied. Codex AI;
attributed actual DATA, source readout and compact Green patch proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.Accessibility
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
local notation "X" => Space (m+1)

theorem exists_actual_superquadratic_DATA_paired_joined_greenGerms
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens X)
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (hn : 3 ≤ m+1)
    (hClosure : closure (D.carrier : Set X)⊆Dhat.carrier)
    (hExterior : (O : Set X)=(Dhat.carrier : Set X)\closure (D.carrier : Set X))
    (hFront : frontier (O : Set X)=frontier (D.carrier : Set X)∪frontier (Dhat.carrier : Set X))
    (hp : 2<p) (γ1 γ2 : X→ℝ) (a1 a2 : X→X)
    (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (ha1 : ContinuousOn a1 (closure (D.carrier : Set X)))
    (ha2 : ContinuousOn a2 (closure (D.carrier : Set X)))
    (hne1 : ∀ x∈frontier (D.carrier : Set X),a1 x≠0)
    (hne2 : ∀ x∈frontier (D.carrier : Set X),a2 x≠0)
    (hData : actualSuperquadraticDataForm D hp γ1 a1 hγ1 ha1=
      actualSuperquadraticDataForm D hp γ2 a2 hγ2 ha2)
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set X))
    (hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE))
    (hBsym : ∀ u v : partialDirichletH1 O (frontier (Dhat.carrier : Set X)),
      exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE u v=
        exteriorMatrixForm O (frontier (Dhat.carrier : Set X)) bE v u)
    (T1 T2 : Set X) (hT1 : IsOpen T1) (hT2 : IsOpen T2)
    (hTD1 : T1⊆Dhat.carrier) (hTD2 : T2⊆Dhat.carrier)
    (hTA1 : T1⊆exteriorAccessible D.carrier a1)
    (hTA2 : T2⊆exteriorAccessible D.carrier a2)
    (hΓT1 : frontier (D.carrier : Set X)⊆T1)
    (hΓT2 : frontier (D.carrier : Set X)⊆T2)
    (g1 g2 : CalderonN.MetricField (m+1))
    (hg1 : CalderonN.SmoothMetric T1 g1)
    (hg2 : CalderonN.SmoothMetric T2 g2)
    (hMatchD1 : ∀ x∈(D.carrier : Set X)∩T1,∀ i j,
      CalderonN.divergenceCoeff g1 x i j=LinearizedLocal.coefficient p γ1 a1 i j x)
    (hMatchD2 : ∀ x∈(D.carrier : Set X)∩T2,∀ i j,
      CalderonN.divergenceCoeff g2 x i j=LinearizedLocal.coefficient p γ2 a2 i j x)
    (hMatchO1 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈T1 → CalderonN.divergenceCoeff g1 x i j=bE i j x)
    (hMatchO2 : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set X),
      x∈T2 → CalderonN.divergenceCoeff g2 x i j=bE i j x) :
    ∃ H1 H2 : X×X→ℝ,
      CalderonN.GreenGerm T1 g1 H1 ∧ CalderonN.GreenGerm T2 g2 H2 ∧
      Measurable H1 ∧ Measurable H2 ∧
      EqOn H1 H2 (CalderonN.OffDiagonal ((O : Set X)∩T1∩T2)) := by
  classical
  obtain ⟨H1,hGG1,hMeas1,_hSym1,_hZero1,hFam1⟩ :=
    exists_actual_superquadratic_joined_greenGerm
      D Dhat O hn hClosure hExterior hFront hp γ1 a1 hγ1 ha1 hne1 bE hB hBsym
        T1 hT1 hTD1 hTA1 hΓT1 g1 hg1 hMatchD1 hMatchO1
  obtain ⟨H2,hGG2,hMeas2,_hSym2,_hZero2,hFam2⟩ :=
    exists_actual_superquadratic_joined_greenGerm
      D Dhat O hn hClosure hExterior hFront hp γ2 a2 hγ2 ha2 hne2 bE hB hBsym
        T2 hT2 hTD2 hTA2 hΓT2 g2 hg2 hMatchD2 hMatchO2
  refine ⟨H1,H2,hGG1,hGG2,hMeas1,hMeas2,?_⟩
  intro q hq
  let K : Set X := {q.1,q.2}
  have hK : IsCompact K :=
    (isCompact_singleton : IsCompact ({q.2} : Set X)).insert q.1
  have hK1 : K⊆T1 := by
    intro x hx
    change x=q.1 ∨ x=q.2 at hx
    rcases hx with rfl | rfl
    · exact hq.1.1.2
    · exact hq.2.1.1.2
  have hK2 : K⊆T2 := by
    intro x hx
    change x=q.1 ∨ x=q.2 at hx
    rcases hx with rfl | rfl
    · exact hq.1.2
    · exact hq.2.1.2
  obtain ⟨⟨w1⟩,hEq1⟩ := hFam1 K hK hK1
  obtain ⟨⟨w2⟩,hEq2⟩ := hFam2 K hK hK2
  have hq1 : q∈CalderonN.OffDiagonal (w1.room : Set X) :=
    ⟨w1.covers (Or.inr (by simp [K])),w1.covers (Or.inr (by simp [K])),hq.2.2⟩
  have hq2 : q∈CalderonN.OffDiagonal (w2.room : Set X) :=
    ⟨w2.covers (Or.inr (by simp [K])),w2.covers (Or.inr (by simp [K])),hq.2.2⟩
  have hΓO : frontier (Dhat.carrier : Set X)⊆frontier (O : Set X) := by
    rw [hFront]
    exact subset_union_right
  have hCompare := SuperquadraticCompactGreenWindow.kernel_agree_exterior_of_actual_DATA
    D Dhat O hExterior hFront hp γ1 γ2 a1 a2 hγ1 hγ2 ha1 ha2 hData bE hB hΓO w1 w2
  have hqBoth : q∈CalderonN.OffDiagonal
      ((w1.room⊓w2.room⊓O : Opens X) : Set X) :=
    ⟨⟨⟨hq1.1,hq2.1⟩,hq.1.1.1⟩,⟨⟨hq1.2.1,hq2.2.1⟩,hq.2.1.1.1⟩,hq.2.2⟩
  exact (hEq1 w1 hq1).trans ((hCompare hqBoth).trans (hEq2 w2 hq2).symm)

end WeightedCalderon.PhysicalExterior
