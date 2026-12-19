module
public import ActualCompactPosDefNativeFiniteMatrix
public import ActualLocalNativeFiniteForcingFamily
public import ActualLocalNativeLoadCongruence
/-! Genuine finite native matrix/force models for the ORIGINAL local
divergence equation. Compact positivity derives coercivity; true scalar
cutoffs realize every forcing row in W(k,2); a constructed COMMON open
room retains the exact all-H10 equation for the SAME unknown. Actual
top Holder bounds and literal field values hold on the true closed core.
The TRUE compact perturbation of cI is retained explicitly for the higher
normal-coefficient model construction. No global PDE or native
forcing/coefficient regularity certificate is
supplied. Codex AI; attributed reviewed compact matrix, actual
forcing graph and true supported-test locality proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ContDiff ENNReal Sobolev InnerProductSpace NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m k : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_local_native_finite_compact_divergence_model
    (hk : 0 < k) (P : X) (hP : P (Fin.last m)=0) {R : ℝ} (hR : 0 < R)
    (K S : Set X) (hK : IsCompact K)
    (hBall : {x : X | 0 ≤ x (Fin.last m)}∩ball P (4*R) ⊆ K) (hKS : K ⊆ S)
    (a : Fin (m+1) → Fin (m+1) → X → ℝ)
    (ha : ∀ i j,ContDiff ℝ k (a i j))
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => a i j x))
    (f : Fin (m+1) → X → ℝ) (hf : ∀ i,ContDiff ℝ k (f i))
    (CA CF α : ℝ≥0)
    (hATop : ∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ k (a i j)) K)
    (hFTop : ∀ i,HolderOnWith CF α (iteratedFDeriv ℝ k (f i)) K)
    (A0 : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ Ω)
    (F0 : Fin (m+1) → DerivLp (m+1) 2 Ω)
    (hA0 : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈K → A0 i j x=a i j x)
    (hF0 : ∀ i,∀ᵐ x ∂domainMeasure (m+1) Ω,x∈K → F0 i x=f i x)
    (U : H¹₀(Ω))
    (hWeak : ∀ V : H¹₀(Ω),
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉S → baseCoordCLM V x=0) →
      variableCoeffForm (multiplicationCoefficientOperator A0) U V=
        ∑ i,⟪F0 i,derivCoordCLM i V⟫_ℝ) :
    ∃ (c : ℝ) (g : Fin (m+1) → Fin (m+1) → X → ℝ)
      (q : Fin (m+1) → X → ℝ)
      (B : Fin (m+1) → Fin (m+1) → W^{k,∞}(Ω))
      (F : Fin (m+1) → W^{k,2}(Ω))
      (CLip : Fin (m+1) → Fin (m+1) → ℝ≥0) (O : Set X),
      0 < c ∧
      (∀ i j,ContDiff ℝ k (g i j)) ∧
      (∀ i j,HasCompactSupport (fun x => g i j x-(if i=j then c else 0))) ∧
      (∀ i,ContDiff ℝ k (q i)) ∧
      (∀ i,HasCompactSupport (q i)) ∧
      (∀ i j,LipschitzWith (CLip i j) (g i j)) ∧
      (∀ i j (β : DerivIndex (m+1) k),
        (wkpCoordinateCLM β (B i j) : X → ℝ) =ᵐ[domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (g i j) x) ∧
      (∀ i (β : DerivIndex (m+1) k),
        (wkpCoordinateCLM β (F i) : X → ℝ) =ᵐ[domainMeasure (m+1) Ω]
          fun x => PDE.iteratedPartialDeriv β.toList (q i) x) ∧
      (∀ i j,(wkpBaseCoordinateCLM (B i j) : X → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] g i j) ∧
      (∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] q i) ∧
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (B i j)) c ∧
      IsOpen O ∧ P∈O ∧
      closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)} ⊆ O ∧ O ⊆ ball P (R/2) ∧
      (∀ i j,EqOn (g i j) (a i j)
        (closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,EqOn (q i) (f i)
        (closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ x∈closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)},
        Matrix.PosDef (fun i j => g i j x)) ∧
      (∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ k (g i j))
        (closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,HolderOnWith CF α (iteratedFDeriv ℝ k (q i))
        (closedBall P (R/4)∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ V : H¹₀(Ω),
        (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉O → baseCoordCLM V x=0) →
        variableCoeffForm
          (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (B i j))) U V=
        ∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ := by
  classical
  let H : Set X := {x | 0 ≤ x (Fin.last m)}
  let K0 := closedBall P (R/4)∩H
  have hCoreK : closedBall P R∩H ⊆ K := by
    intro x hx
    apply hBall
    refine ⟨hx.2,?_⟩
    have hd : dist x P ≤ R := hx.1
    change dist x P < 4*R
    linarith only [hd,hR]
  have hK0Core : K0 ⊆ closedBall P R∩H := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by linarith only [hR]) hx.1,hx.2⟩
  have hK0K : K0 ⊆ K := hK0Core.trans hCoreK
  have hHalfClosed : IsClosed H :=
    isClosed_le continuous_const (EuclideanSpace.proj (Fin.last m)).continuous
  have hK0 : IsCompact K0 := (isCompact_closedBall P (R/4)).of_isClosed_subset
    (isClosed_closedBall.inter hHalfClosed) inter_subset_left
  have hK0Half : K0 ⊆ ball P (R/2) := by
    intro x hx
    have hd : dist x P ≤ R/4 := hx.1
    change dist x P < R/2
    linarith only [hd,hR]
  have hHalfCore : ball P (R/2) ⊆ closedBall P R :=
    fun x hx => closedBall_subset_closedBall (by linarith only [hR])
      (ball_subset_closedBall hx)
  have hUpperClosed (x : X) (hx : x∈Ω) : x∈H := by
    change 0 < x (PDE.Common.lastIndex (n := m+1)) at hx
    simpa [H,PDE.Common.lastIndex,Fin.last] using hx.le
  obtain ⟨c,g,B,CLip,hc,hg,hgc,hLip,hARead,hABase,hNative,hClassEq,hModelTop,hEqual,hForm⟩ :=
    exists_actual_compact_posDef_native_finite_matrix hk P hR K hK hBall
      a ha hPos CA α hATop A0 hA0
  have hFOn (i : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈ball P (R/2) → F0 i x=f i x := by
    filter_upwards [hF0 i,
      ae_restrict_mem (HalfSpace.isOpen_upper (n := m+1)).measurableSet] with x hf0 hxΩ
    intro hx
    exact hf0 (hCoreK ⟨hHalfCore hx,hUpperClosed x hxΩ⟩)
  obtain ⟨V,q,F,hV,hK0V,hVHalf,hq,hFRead,hFBase,hFOld⟩ :=
    exists_actual_common_local_native_finite_forcing_family F0 f hf K0
      (ball P (R/2)) hK0 isOpen_ball hK0Half hFOn
  let O := V∩ball P (R/2)
  have hO : IsOpen O := hV.inter isOpen_ball
  have hK0O : K0 ⊆ O := fun x hx => ⟨hK0V hx,hK0Half hx⟩
  have hOP : P∈O := by
    apply hK0O
    refine ⟨?_,?_⟩
    · exact mem_closedBall_self (by positivity)
    · change 0 ≤ P (Fin.last m)
      exact hP.ge
  have hOClosed : O ⊆ closedBall P R := fun x hx => hHalfCore hx.2
  have hqTop (i : Fin (m+1)) :
      HolderOnWith CF α (iteratedFDeriv ℝ k (q i)) K0 := by
    have hJet (x : X) (hx : x∈K0) :
        iteratedFDeriv ℝ k (q i) x=iteratedFDeriv ℝ k (f i) x := by
      have hGerm : q i =ᶠ[𝓝 x] f i := by
        filter_upwards [hV.mem_nhds (hK0V hx)] with y hy
        exact (hq i).2.2.2 hy
      exact (hGerm.iteratedFDeriv ℝ k).eq_of_nhds
    intro x hx y hy
    rw [hJet x hx,hJet y hy]
    exact hFTop i x (hK0K hx) y (hK0K hy)
  have hGSmall (i j : Fin (m+1)) : EqOn (g i j) (a i j) K0 :=
    (hClassEq i j).mono hK0Core
  have hGTopSmall (i j : Fin (m+1)) :
      HolderOnWith CA α (iteratedFDeriv ℝ k (g i j)) K0 :=
    (hModelTop i j).mono (fun x hx =>
      ⟨closedBall_subset_closedBall (by linarith only [hR]) hx.1,hx.2⟩)
  have hPosSmall : ∀ x∈K0,Matrix.PosDef (fun i j => g i j x) := by
    intro x hx
    have hM : (fun i j => g i j x)=(fun i j => a i j x) :=
      funext (fun i => funext (fun j => hGSmall i j hx))
    rw [hM]
    exact hPos x (hK0K hx)
  refine ⟨c,g,q,B,F,CLip,O,hc,hg,hgc,(fun i => (hq i).1),
    (fun i => (hq i).2.1),hLip,hARead,hFRead,hABase,hFBase,hNative,
    hO,hOP,hK0O,(fun x hx => hx.2),hGSmall,
    (fun i => (hq i).2.2.2.mono hK0V),hPosSmall,hGTopSmall,hqTop,?_⟩
  intro T hTest
  have hSuppClosed : ∀ᵐ x ∂domainMeasure (m+1) Ω,
      x∉closedBall P R → baseCoordCLM T x=0 :=
    hTest.mono (fun x hx hn => hx (fun hxO => hn (hOClosed hxO)))
  have hSuppS : ∀ᵐ x ∂domainMeasure (m+1) Ω,x∉S → baseCoordCLM T x=0 := by
    filter_upwards [hTest,
      ae_restrict_mem (HalfSpace.isOpen_upper (n := m+1)).measurableSet] with x hx hxΩ
    intro hn
    apply hx
    intro hxO
    exact hn (hKS (hCoreK ⟨hOClosed hxO,hUpperClosed x hxΩ⟩))
  have hOldNew (i : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈O →
        F0 i x=(wkpBaseCoordinateCLM (F i) : X → ℝ) x :=
    (hFOld i).mono (fun x hx hxO => (hx hxO.1).symm)
  calc
    _=variableCoeffForm (multiplicationCoefficientOperator A0) U T :=
      hForm U T hSuppClosed
    _=∑ i,⟪F0 i,derivCoordCLM i T⟫_ℝ := hWeak T hSuppS
    _=_ := actual_local_native_vector_load_congr
      (HalfSpace.isOpen_upper (n := m+1)).measurableSet F0
      (fun i => wkpBaseCoordinateCLM (F i)) O hOldNew T hTest

end WeightedCalderon.CriticalRegularity
