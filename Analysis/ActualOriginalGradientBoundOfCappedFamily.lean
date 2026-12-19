module
public import ActualScalarLimitOfBoundedCappedFamily
public import GlobalBoundedOriginalPGraph
public import NativeOriginalWeakSolution
/-! The SAME supplied common bound survives actual scalar cap compactness,
original compact-test PDE, genuine original-p affine trace upgrade, and
uniqueness for EVERY original weak state. This auxiliary theorem takes a
true cap family, not a convergence/PDE-limit certificate. The final affine
source root constructs the entire family. Codex AI
reuses attributed native cap-limit/exponent/uniqueness proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem actual_original_gradient_bound_of_bounded_capped_family
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1<p) (γ : Space (m+1)→ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1)→ℝ) (hf : ContDiff ℝ ∞ f)
    (G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hbase : (wkpBaseCoordinateCLM G : Space (m+1)→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]f)
    (hgrad : (wkpGradientCLM G : Space (m+1)→Space (m+1))=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]gradient f)
    (E0 N : ℝ) (hE0 : 0≤E0) (hN : 0<N)
    (ε L : ℕ→ℝ) (hε : ∀j,0<ε j) (hε1 : ∀j,ε j≤1) (hL : ∀j,1≤L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ→WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (htrace : ∀j,U j-G∈wkp0SubmoduleOn (n:=m+1) (k:=1) (p:=2) (Ω:=(D.carrier : Set (Space (m+1)))))
    (hweak : ∀j,∀T:Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫x,nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂SobolevSpace.domainMeasure (m+1) D.carrier)=0)
    (henergy : ∀j,(∫x,nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂SobolevSpace.domainMeasure (m+1) D.carrier)≤E0)
    (hcap : ∀j,∀ᵐx∂SobolevSpace.domainMeasure (m+1) D.carrier,‖wkpGradientCLM (U j) x‖≤N) :
    ∀ (u : Space (m+1) → ℝ) (g : Space (m+1) → Space (m+1)),
      IsWeakSolution D.carrier p γ u g →
      SameTrace D.carrier p u f g (gradient f) →
      ∀ᵐ x ∂volume.restrict (D.carrier : Set (Space (m+1))), ‖g x‖ ≤ N := by
  letI : NeZero (m+1) := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  letI := D.geometricAtlas
  obtain ⟨φ,Q,W,hφ,hQbase,hQgrad,hW0,hWmem,hi,hI,hWlim,hWcap⟩ :=
    exists_actual_scalar_limit_of_bounded_capped_family D hn p hp γ hγ f hf G hbase hgrad
      E0 N hE0 hN ε L hε hε1 hL hεlim hLlim U htrace hweak henergy hcap
  obtain ⟨b,O,_,_,_,hb,hbc,hKO,hmatch,_,_,_,_⟩ :=
    exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x))
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T)
        (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x
        ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0 := by
    obtain ⟨hit,hzt⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
          nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hit.congr heq.symm,(integral_congr_ae heq).trans hzt⟩
  have hflux := global_capped_gradient_limit_original_flux_equation (by omega : 0 < m+1)
    D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc
    (ε ∘ φ) (L ∘ φ) (fun j => hε (φ j)) (fun j => hε1 (φ j)) (fun j => hL (φ j))
    (hεlim.comp hφ.tendsto_atTop) (hLlim.comp hφ.tendsto_atTop) (fun j => U (φ j))
    (fun j => hweakb (φ j)) E0 hE0 (fun j => henergy (φ j)) (fun x => wkpGradientCLM W x)
    (Lp.memLp (wkpGradientCLM W)).aestronglyMeasurable hWlim
  have hfmem := Nonlinear.memW1p_of_smooth_near_closure D p
    (⊤ : TopologicalSpace.Opens (Space (m+1))) (subset_univ _) f hf.contDiffOn
  let P := hfmem.toAtlasSobolev
  have hPbase : (wkpBaseCoordinateCLM P : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] f :=
    hfmem.toAtlasSobolev_value_ae
  have hPgrad : (wkpGradientCLM P : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] gradient f :=
    hfmem.toAtlasSobolev_gradient_ae
  have hPQ (d : DerivIndex (m+1) 1) :
      (wkpCoordinateCLM d P : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
          (wkpCoordinateCLM d Q : Space (m+1) → ℝ) := by
    rcases d.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
    · exact hPbase.trans hQbase.symm
    · filter_upwards [wkpGradientCLM_apply_ae P,wkpGradientCLM_apply_ae Q,hPgrad,hQgrad]
        with x hp' hq' hpf hqf
      exact (hp' i).symm.trans (by rw [hpf,hqf]) |>.trans (hq' i)
  obtain ⟨V,hV0,hVrow⟩ :=
    exists_native_affine_minimum_exponent_upgrade hn D.bounded p hp Q W P hPQ hW0 hWmem
  have hVW := native_gradient_eq_ae_of_coordinate_eq_ae V W hVrow
  have hVcap : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      ‖wkpGradientCLM V x‖ ≤ N := by
    filter_upwards [hVW,hWcap] with x hx hnx
    simpa only [hx] using hnx
  have hcompact (ψ : TestFunctionOn (m+1) (D.carrier : Set (Space (m+1)))) :
      (∫ x, ⟪(γ x * ‖wkpGradientCLM V x‖^(p-2)) • wkpGradientCLM V x,
        gradient ψ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0 := by
    obtain ⟨hit,hzt⟩ := hflux ψ
    have heq : (fun x => ⟪(γ x * ‖wkpGradientCLM V x‖^(p-2)) • wkpGradientCLM V x,
        gradient ψ.1.toFun x⟫_ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
          (fun x => ⟪(Real.exp (b x) * ‖wkpGradientCLM W x‖^(p-2)) • wkpGradientCLM W x,
            gradient ψ.1.toFun x⟫_ℝ) := by
      filter_upwards [hVW,hγeq] with x hx hγx
      rw [hx,hγx]
    exact (integral_congr_ae heq).trans hzt
  obtain ⟨hsolution,hVtrace⟩ := original_weak_solution_of_native_compact_tests
    D hn p hp γ hγ f P V hPbase hPgrad hV0 hcompact
  intro u g hu ht
  have hga := (weakDirichlet_unique_of_smoothWeight D hn hγ hsolution hu
    (sameTrace_of_same_extension hp hsolution.2.1 hu.2.1 hfmem hVtrace ht)).2
  filter_upwards [hVcap,hga] with x hx heq
  change ‖g x‖ ≤ N
  rw [← heq]
  exact hx

end WeightedCalderon.Extension
end
