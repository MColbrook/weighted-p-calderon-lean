module

public import NativePairedGreenCoordinatesRange
public import HarmonicFamilyCoordinates
public import PairedSmoothCharts

/-! Paired harmonic coordinate charts and a full finite Hessian frame from original native distribution Green data. Actual same finite poles and coefficients are used on both sides. The second map has the same value and differential at the contact because the genuine smooth families agree on an open set with that contact in its closure. No GreenGerm, column L1, smooth-source, inverse, coordinate or frame certificate is assumed. AI assembly Codex AI adapts root PairedFiniteGreenPoleHessianCharts with its authorship disclosed; checked paired IFT, true metric covariance and second-jet transport retain their pinned attribution. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_native_paired_finite_green_pole_hessian_charts
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g₁ : MetricField (m+1)) (hg₁ : SmoothMetric (S : Set Y) g₁)
    (T₁ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₁ hg₁ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₁ x ∂volume.restrict (S : Set Y))
    (hSym₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₁ Ψ = T₁ (nativeProductTestSwap S S Ψ))
    (G₁ : Y × Y → ℝ) (hG₁ : ContDiffOn ℝ ∞ G₁ (OffDiagonal (S : Set Y)))
    (hToff₁ : T₁.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₁ z.1*G₁ z*chartVolume g₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (g₂ : MetricField (m+1)) (hg₂ : SmoothMetric (S : Set Y) g₂)
    (T₂ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₂ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₂ hg₂ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₂ x ∂volume.restrict (S : Set Y))
    (hSym₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₂ Ψ = T₂ (nativeProductTestSwap S S Ψ))
    (G₂ : Y × Y → ℝ) (hG₂ : ContDiffOn ℝ ∞ G₂ (OffDiagonal (S : Set Y)))
    (hToff₂ : T₂.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₂ z.1*G₂ z*chartVolume g₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (hConn : IsConnected (S : Set Y))
    {W A : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    (hGreen : EqOn G₁ G₂ (OffDiagonal W))
    (hA : IsOpen A) (hAne : A.Nonempty) (hAW : A ⊆ W)
    (P : Y) (hP : P ∈ (S : Set Y)) (hPW : P ∈ closure W) (hPA : P ∉ A) :
    ∃ (k : ℕ) (a : Fin k → A)
      (c : Fin (m+1) → (Fin k → ℝ)) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ))
      (e₁ e₂ : OpenPartialHomeomorph Y Y),
      Function.Injective a ∧ P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ (S : Set Y) ∧ e₂.source ⊆ (S : Set Y) ∧
      (∀ x ∈ e₁.source,∀ i,x ≠ (a i : Y)) ∧
      (∀ x ∈ e₂.source,∀ i,x ≠ (a i : Y)) ∧
      e₁.target = e₂.target ∧ e₁ P = e₂ P ∧
      (∀ x ∈ e₁.source,∀ i,e₁ x i =
        finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (c i) x) ∧
      (∀ x ∈ e₂.source,∀ i,e₂ x i =
        finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) (c i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      CalderonN.SmoothMetric e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.SmoothMetric e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      CalderonN.HarmonicCoordinates e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.HarmonicCoordinates e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₁.target
        (CalderonN.pullbackMetric g₁ e₁.symm)
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₂.target
        (CalderonN.pullbackMetric g₂ e₂.symm)
        (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm)) ∧
      LinearIndependent ℝ (fun i => CalderonN.hessian
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ P)) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian
          (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ P)) ↔
          H.transpose = H ∧ (((CalderonN.pullbackMetric g₁ e₁.symm) (e₁ P))⁻¹ * H).trace = 0) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ P ∈ closure O ∧
       EqOn e₁.symm e₂.symm O ∧
       ∀ d : Fin k → ℝ,EqOn
         (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)
         (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) O) := by
  classical
  have hAS : A ⊆ (S : Set Y) := hAW.trans hWS
  obtain ⟨k,a,U,hU,hPU,hu₁,ha,hUΩ,hAvoid,hH₁,hRange⟩ :=
    exists_native_finite_pole_family_with_full_secondJet_range_at_point
      hn S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁ hConn P hP hA hAne hAS hPA
  let u₁ := finiteScalarFamily (fun i x => G₁ (x,(a i : Y)))
  let u₂ := finiteScalarFamily (fun i x => G₂ (x,(a i : Y)))
  let hHK₂ := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂
  have hH₂ : ∀ d : Fin k → ℝ,CalderonN.Harmonic U g₂ (u₂ d) :=
    offDiagonal_finite_green_pole_family_harmonic S.isOpen hU hUΩ hg₂ hHK₂
      (fun i => (a i : Y)) (fun i => hAS (a i).property) hAvoid
  let hu₂ := fun d => (hH₂ d).1
  have hgs₁ : CalderonN.SmoothMetric U g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hUΩ,fun x hx => hg₁.2 x (hUΩ hx)⟩
  have hgs₂ : CalderonN.SmoothMetric U g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hUΩ,fun x hx => hg₂.2 x (hUΩ hx)⟩
  have hEq (d : Fin k → ℝ) : EqOn (u₁ d) (u₂ d) (W ∩ U) := by
    intro x hx
    change (∑ i,d i*G₁ (x,(a i : Y))) = ∑ i,d i*G₂ (x,(a i : Y))
    apply Finset.sum_congr rfl
    intro i _
    rw [hGreen ⟨hx.1,hAW (a i).property,hAvoid x hx.2 i⟩]
  have hex (i : Fin (m+1)) :
      ∃ d : Fin k → ℝ,fderiv ℝ (u₁ d) P =
        PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i :=
    CalderonPatch.exists_source_fderiv_of_harmonicJetRange
      hU hPU (hg₁.2 P hP) u₁ hu₁ hRange _
  choose c hc using hex
  let F₁ : Y → Y := fun x => WithLp.toLp 2 (fun i => u₁ (c i) x)
  let F₂ : Y → Y := fun x => WithLp.toLp 2 (fun i => u₂ (c i) x)
  have hF₁ : ContDiffOn ℝ ∞ F₁ U :=
    (contDiffOn_piLp 2).mpr (fun i => hu₁ (c i))
  have hF₂ : ContDiffOn ℝ ∞ F₂ U :=
    (contDiffOn_piLp 2).mpr (fun i => hu₂ (c i))
  have hD : HasFDerivAt F₁ (ContinuousLinearMap.id ℝ Y) P := by
    apply HasFDerivWithinAt.hasFDerivAt (s := Set.univ) ?_ Filter.univ_mem
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    have hi := ((hu₁ (c i)).contDiffAt (hU.mem_nhds hPU)).differentiableAt (by simp)
    simpa only [ContinuousLinearMap.comp_id] using
      (hc i ▸ hi.hasFDerivAt).hasFDerivWithinAt
  have hInv : (fderiv ℝ F₁ P).IsInvertible := by
    rw [hD.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  let W₀ := W ∩ U
  have hW₀ : IsOpen W₀ := hW.inter hU
  have hPW₀ : P ∈ closure W₀ :=
    sourceContact_mem_closure_inter hPW (hU.mem_nhds hPU)
  have hEqF : EqOn F₁ F₂ W₀ := by
    intro x hx
    ext i
    exact hEq (c i) hx
  obtain ⟨e₁,e₂,hP₁,hP₂,hs₁,hs₂,ht,hpoint,hEq₁,hEq₂,he₁,hi₁,he₂,hi₂,hEqe⟩ :=
    exists_paired_smooth_charts_of_closure_agreement
      hU hW₀ hPU hPW₀ hF₁ hF₂ hEqF hInv
  have hComp₁ : ∀ x ∈ e₁.source,∀ i,e₁ x i = u₁ (c i) x :=
    fun x hx i => congrArg (fun y : Y => y i) (hEq₁ hx)
  have hComp₂ : ∀ x ∈ e₂.source,∀ i,e₂ x i = u₂ (c i) x :=
    fun x hx i => congrArg (fun y : Y => y i) (hEq₂ hx)
  obtain ⟨hmet₁,hcoord₁,hfamily₁⟩ :=
    harmonic_source_family_chart hU hgs₁ u₁ hH₁ c e₁ hs₁ hComp₁ he₁ hi₁
  obtain ⟨hmet₂,hcoord₂,hfamily₂⟩ :=
    harmonic_source_family_chart hU hgs₂ u₂ hH₂ c e₂ hs₂ hComp₂ he₂ hi₂
  obtain ⟨ℓ,b,hLIb,hSpanb⟩ :=
    exists_finite_source_hessian_frame_in_smooth_chart
      hU hgs₁ u₁ hu₁ e₁ hs₁ he₁ hi₁ hP₁ hRange hcoord₁
  have hEqeW : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)) := by
    intro x hx
    exact hEqe ⟨⟨hx.1,hs₁ hx.2.1⟩,hx.2⟩
  obtain ⟨hO,hOsub,hcontact,hinv⟩ :=
    paired_chart_overlap_image e₁ e₂ hW hPW hP₁ hP₂ hEqeW
  refine ⟨k,a,c,ℓ,b,e₁,e₂,ha,hP₁,hP₂,hs₁.trans hUΩ,hs₂.trans hUΩ,
    (fun x hx i => hAvoid x (hs₁ hx) i),
    (fun x hx i => hAvoid x (hs₂ hx) i),
    ht,hpoint,hComp₁,hComp₂,he₁,hi₁,he₂,hi₂,hmet₁,hmet₂,hcoord₁,hcoord₂,
    hfamily₁,hfamily₂,hLIb,hSpanb,hO,hOsub,hcontact,hinv,?_⟩
  intro d z hz
  obtain ⟨x,hx,rfl⟩ := hz
  change u₁ d (e₁.symm (e₁ x)) = u₂ d (e₂.symm (e₁ x))
  rw [e₁.left_inv hx.2.1,hEqeW hx,e₂.left_inv hx.2.2]
  exact hEq d ⟨hx.1,hs₁ hx.2.1⟩

end WeightedCalderon.DistributionRegularity
end
