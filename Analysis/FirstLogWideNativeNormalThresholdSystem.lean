module

public import FirstLogNativeNormalThresholdSystem
public import NativeReferenceThresholdAnnulus

/-! First-log uniform adaptation by Codex AI of the attributed source proof.
 Actual native normal law at its OWN amplitude mu under a FIXED wider all-component cap Dcap*mu. The actual all-parameter active annulus is derived at physical amplitude Dcap*mu and level a/Dcap. The true source all-H1 law is scaled directly by s/mu, not by 1/(Dcap*mu). Its actual upper bound uses the separate normal cap mu. Constants are fixed before all caps/states/amplitudes. No widened boundary alternative or uniform collar is assumed. Adapted with attribution from NativeNormalThresholdSystem, Codex AI. New fixed-ratio transport: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_native_normal_threshold_system {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p N H0 a Dcap : ℝ) (hp : 1<p) (hH0 : 0≤H0)
    (hDcap : 1≤Dcap)
    (ha : 0<a) (ha1 : a≤1) :
    ∃ K0 α Λ M : ℝ,0<K0 ∧ 0<α ∧ 0≤Λ ∧ 0<M ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ (ϑ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K ϑ W H J CJ Q S A B GQ GS →
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      (∀ l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H (Fin.last m) l j x|≤H0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ x=1 → nativeFluxOwnLoad Q x=0) →
      ∀ (P : EuclideanSpace ℝ (Fin m)) (R s : ℝ),
      0<R → R≤1 → R≤μ → |s|≤1 →
      ball (joinTangentialNormal (P,0)) R⊆K →
      (∀ x∈ball (joinTangentialNormal (P,0)) R,χ x=1) →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) R →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) R →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ) →
      let σ : ℝ := (ε+(K0*μ)^2)^((p-2)/2)
      let U := (s/μ) • partialDerivCLM (Fin.last m) (W+H)
      let C := nativeNormalSkewCoefficient A B (Fin.last m)
      let F := fun i : Fin (m+1) =>
        (s/μ) • nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear C (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) ∧
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) R →
        |wkpBaseCoordinateCLM U x|≤1 ∧
        (a<wkpBaseCoordinateCLM U x →
          (∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,C i j x*ξ j*ξ i) ∧
          (∀ i j,‖C i j x‖≤Λ*σ) ∧ ∀ j,‖F j x‖≤M*((μ+1)/μ)*σ)) := by
  have hDpos : 0<Dcap := lt_of_lt_of_le zero_lt_one hDcap
  have haD : 0<a/Dcap := div_pos ha hDpos
  have haD1 : a/Dcap≤1 := (div_le_one₀ hDpos).mpr (ha1.trans hDcap)
  obtain ⟨Kbase,θ,hKbase,hθ,hθ1,hAnn⟩ := exists_actual_native_reference_threshold_annulus
    E (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt f hf hfc
      (a/Dcap) haD haD1
  let K0 : ℝ := Kbase*Dcap
  have hK0 : 0<K0 := mul_pos hKbase hDpos
  obtain ⟨α,Λ,Cg,hα,hΛ,hCg,hBound⟩ := exists_first_log_uniform_native_full_normal_active_bounds
    E hE hEi K hK hKt J0 J1 hJ1 p θ (K0*N) H0 hp hθ hθ1 hH0
  refine ⟨K0,α,Λ,Cg*(K0+1),hK0,hα,hΛ,by positivity,?_⟩
  intro b hb hbc hlog μ ε L hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hW hH hHess hzero
    P R s hR hR1 hRμ hs hballK hχball hcap hcapN σ U C F
  let O : Set (EuclideanSpace ℝ (Fin (m+1))) :=
    ball (joinTangentialNormal (P,0)) R∩
      {x | a*μ≤|wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|}
  have hOK : O⊆K := inter_subset_left.trans hballK
  have hχO : ∀ x∈O,χ x=1 := fun x hx => hχball x hx.1
  have hμν : μ≤Dcap*μ := by nlinarith only [hDcap,hμ]
  have hlevel : (a/Dcap)*(Dcap*μ)=a*μ := by field_simp <;> ring
  have hAnn0 := hAnn W H hW hH P R (Dcap*μ) hR (hRμ.trans hμν) hcap
  have hAnnO : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈O →
      θ*(K0*μ)≤‖chartGradientMap E x
        ((nativeH1GradientField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          (W+H)).val (baseIndex (m+1) 1) x)‖ ∧
      ‖chartGradientMap E x
        ((nativeH1GradientField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          (W+H)).val (baseIndex (m+1) 1) x)‖≤K0*μ ∧
      θ*(K0*μ)≤‖chartGradientMap E x
        ((nativeH1NormalReferenceField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          W H (Fin.last m)).val (baseIndex (m+1) 1) x)‖ ∧
      ‖chartGradientMap E x
        ((nativeH1NormalReferenceField ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
          W H (Fin.last m)).val (baseIndex (m+1) 1) x)‖≤K0*μ :=
    hAnn0.mono (fun x hx hy => by
      have hr := hx (hballK hy.1) hy.1 (by rw [hlevel];exact hy.2)
      simpa only [K0,mul_assoc] using hr)
  have hc := hBound b hb (K0*μ) ε L (mul_pos hK0 hμ)
    (mul_le_mul_of_nonneg_left hμN hK0.le) hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hlog
    hzero O hOK hχO hHess hAnnO
  have hLaw := hsys.2.2.2.2.2.2.2
  refine ⟨native_all_H1_vector_equation_smul _ _ _ hLaw (s/μ),?_⟩
  have hbase := native_state_smul_base_ae (partialDerivCLM (Fin.last m) (W+H)) (s/μ)
  have hFs := ae_all_iff.mpr (fun i : Fin (m+1) =>
    Lp.coeFn_smul (s/μ) (nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i))
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [hbase,hcapN,hc,hFs] with x hx hNx hcx hFx
  intro hxball
  have ht : |s/μ|≤1/μ := by
    rw [abs_div,abs_of_pos hμ]
    exact div_le_div_of_nonneg_right hs hμ.le
  have habs : |wkpBaseCoordinateCLM U x|≤
      |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|/μ := by
    rw [hx,abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (by ring)
  have hu1 : |wkpBaseCoordinateCLM U x|≤1 := habs.trans (by
    exact (div_le_one₀ hμ).2 (hNx hxball))
  refine ⟨hu1,?_⟩
  intro hu
  have hactive : a*μ≤|wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x| := by
    have hh := hu.trans_le ((le_abs_self _).trans habs)
    have hh' := (lt_div_iff₀ hμ).mp hh
    linarith
  obtain ⟨hell,hentry,hload⟩ := hcx ⟨hxball,hactive⟩
  refine ⟨hell,hentry,?_⟩
  intro j
  have hnorm := relative_normal_load_size_budget μ K0 Cg σ s hμ
    hK0.le hCg.le hσ.le hs _ (hload j)
  exact (congrArg norm (hFx j)).trans_le hnorm

end WeightedCalderon.CriticalRegularity
