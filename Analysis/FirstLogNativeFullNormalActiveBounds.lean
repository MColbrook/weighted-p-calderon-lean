module

public import SourceFullNormalSystem
public import FirstLogCappedChartNormalStructure
public import FullNormalRelativeLoad

/-! True FIRST-log uniform native full-normal active bounds. The SAME actual system and actual/source Piola-zero core are retained. Only genuine AE budgets for b/Db at physical inverse-chart points enter; constants precede every log/cap/state. BOTH attained annuli and original sigma explicit. No outside-domain budget, no Hessian log, no normal trace or reflected equation supplied. Attributed direct adaptation of NativeFullNormalActiveBounds and actual normal vector algebra. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_full_normal_active_bounds {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p θ N H0 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ≤1) (hH0 : 0≤H0) :
    ∃ α Λ C : ℝ,0 < α ∧ 0≤Λ ∧ 0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L : ℝ,0 < μ → μ≤N → 0 < ε → 1≤L →
      ∀ (ϑ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K ϑ W H J CJ Q S A B GQ GS →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ x=1 → nativeFluxOwnLoad Q x=0) →
      ∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),O ⊆ K → (∀ x ∈ O,χ x=1) →
      (∀ l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H (Fin.last m) l j x|≤H0) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H)
      let R := nativeH1NormalReferenceField D W H (Fin.last m)
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        θ*μ≤‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖≤μ ∧
        θ*μ≤‖chartGradientMap E x (R.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (R.val (baseIndex (m+1) 1) x)‖≤μ) →
      let σ : ℝ := (ε+μ^2)^((p-2)/2)
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        (∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,ξ i*ξ i)≤
          ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i) ∧
        (∀ i j,‖nativeNormalSkewCoefficient A B (Fin.last m) i j x‖≤Λ*σ) ∧
        ∀ i,‖nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i x‖≤C*σ*(μ+1) := by
  obtain ⟨α,Λ0,Cg,hα,hΛ0,hCg,hstruct⟩ :=
    exists_first_log_uniform_capped_chart_relative_normal_structure
      E hE hEi K hK hKt J0 J1 hJ1 p θ N hp hθ hθ1
  let L0 : ℝ := (((m+1 : ℕ) : ℝ)^2+((m+1 : ℕ) : ℝ))*Λ0*H0+(((m+1 : ℕ) : ℝ)+2)*Cg
  have hL0 : 0≤L0 := by dsimp only [L0];positivity
  refine ⟨α,3*Λ0,1+L0,hα,by positivity,by positivity,?_⟩
  intro b hb μ ε L hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hlog hzero O hOK hχO hH
    D P R hband σ
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hJ,hJc,hLip,hJ0,hrows,hglobal,htrue,hLaw⟩ := hsys
  have hskew := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    nativeNormalSkewCoefficient_apply_ae A B (Fin.last m) i j))
  have hpoint : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
      (∀ i j,|B i j x|≤Λ0*σ) ∧
      (∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,ξ i*ξ i)≤
        ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i) ∧
      (∀ i j,‖nativeNormalSkewCoefficient A B (Fin.last m) i j x‖≤(3*Λ0)*σ) ∧
      (∀ i l,|GQ i l x|≤Cg*σ*μ) ∧
      ∀ i l,|GS i l x|≤Cg*σ*μ := by
    filter_upwards [htrue,hskew,hband,hlog] with x ht hcx hbandx hlogx hx
    obtain ⟨hq,hs,ha,hb',hgq,hgs⟩ := ht (hOK hx)
    obtain ⟨hzl,hzu,hrl,hru⟩ := hbandx hx
    obtain ⟨hentries,hmore⟩ := hstruct b hb μ ε L hμ hμN hε hL x (hOK hx)
      (hlogx (hOK hx)).1 (hlogx (hOK hx)).2
      (P.val (baseIndex (m+1) 1) x) (R.val (baseIndex (m+1) 1) x) hzl hzu hrl hru
    obtain ⟨hco,hentry,hgeo⟩ := hmore (Fin.last m)
    let TA := fun i j : Fin (m+1) => (cappedChartStateTensor E p ε L b x
      (P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i
    let TB := fun i j : Fin (m+1) => (cappedChartStateTensor E p ε L b x
      (R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i
    have hcEq : (fun i j => nativeNormalSkewCoefficient A B (Fin.last m) i j x)=
        normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m) := by
      funext i j
      rw [hcx i j]
      simp only [normalSkewAdjustedMatrix,ha,hb',TA,TB]
      rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j
      rw [hb' i j]
      exact (hentries i j).2
    · intro ξ
      have hh := hco ξ
      change (α*σ)*(∑ i,ξ i*ξ i)≤principalEnergy
        (normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m)) ξ at hh
      have heq : principalEnergy (normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m)) ξ=
          ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i := by
        rw [← hcEq]
        unfold principalEnergy
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      exact hh.trans_eq heq
    · intro i j
      have heq := congrFun (congrFun hcEq i) j
      rw [Real.norm_eq_abs,heq]
      exact hentry i j
    · intro i l
      rw [hgq i l]
      exact (hgeo i l).1
    · intro i l
      rw [hgs i l]
      exact (hgeo i l).2
  have hf : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O → nativeFluxOwnLoad Q x=0 :=
    hzero.mono (fun x hx hy => hx (hχO x hy))
  have hbcap (i j : Fin (m+1)) := hpoint.mono (fun x hx hy => (hx hy).1 i j)
  have hqcap (i l : Fin (m+1)) := hpoint.mono (fun x hx hy => (hx hy).2.2.2.1 i l)
  have hscap (i l : Fin (m+1)) := hpoint.mono (fun x hx hy => (hx hy).2.2.2.2 i l)
  have hhcap (i l : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ O → |nativeTangentDatumRow H (Fin.last m) i l x|≤H0 :=
    (hH i l).mono (fun x hx _ => hx)
  have hload := nativeFullNormalLoad_relative_bound_on O B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m)
    Λ0 H0 Cg σ μ hΛ0 hH0 hCg.le hσ.le hμ.le hf hbcap hhcap hqcap hscap
  filter_upwards [hpoint,hload] with x hx hl hy
  refine ⟨(hx hy).2.1,(hx hy).2.2.1,?_⟩
  intro i
  have hh := hl hy i
  change ‖nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i x‖≤L0*σ*(μ+1) at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : L0≤1+L0) hσ.le) (by linarith : 0≤μ+1))

end WeightedCalderon.CriticalRegularity
