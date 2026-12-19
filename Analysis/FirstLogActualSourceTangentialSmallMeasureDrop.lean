module

public import FirstLogActualSourceTangentialRelativeMeasureDecay
public import DyadicMeasureIteration

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 Actual source-native tangential strict small-measure upper drop. Genuine source Caccioppoli and function-only Sobolev yield the nested-ball recurrence; the terminal height gap is RETAINED and cancels exactly in real superlinear iteration. One positive threshold precedes all terminal levels/heights, caps/states/amplitudes/centers/radii. Actual H2 affine trace, smooth face datum and local source row/amplitude/zero-own-load hypotheses remain explicit. No desired energy/recurrence or all-H1 tangential PDE is assumed. Codex AI; reuse attributed source-native energy and pinned real De Giorgi iteration. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_small_measure_upper_drop {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (hqtop : q ≠ (⊤ : ENNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a)
     :
    ∃ δ : ℝ,0 < δ ∧
      ∀ Hamp k0 : ℝ,a ≤ k0 → k0 < Hamp →
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,(hμ : 0 < μ) → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1))) (CJ : ℝ≥0)
        (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeAllGradientRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),l ≠ Fin.last m →
      ∀ (z : EuclideanSpace ℝ (Fin (m+1))),z ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R → R ≤ Hamp-k0 →
      ball z R ⊆ K →
      (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z R →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ a*μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z R →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball z R → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z R →
        wkpBaseCoordinateCLM N x ≤ Hamp*μ) →
      ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball z R ∩ {x | k0*μ < wkpBaseCoordinateCLM N x}) ≤ δ →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (R/2) →
        wkpBaseCoordinateCLM N x ≤ ((Hamp+k0)/2)*μ := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hball⟩ := exists_first_log_uniform_source_tangential_relative_ball_measure_decay
    hq2.le hq hqtop E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  let t : ℝ := q.toReal/2
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < t := by dsimp only [t];linarith
  let g : ℝ := 1/2
  have hg : 0 < g := by norm_num [g]
  obtain ⟨δ,hδ,hIteration⟩ := exists_small_measure_iteration_threshold
    (by positivity : 0 < 4*C) hg zero_lt_one ht
  refine ⟨δ,hδ,?_⟩
  intro Hamp k0 hak0 hk0H b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    ell hl z hz R hR hRgap hBall hdatum Dom P hupper hzero N hNupper hsmall
  let k1 : ℝ := (Hamp+k0)/2
  let d : ℝ := k1-k0
  have hd : 0 < d := by dsimp only [d,k1];linarith only [hk0H]
  have hk1H : k1 ≤ Hamp := by dsimp only [k1];linarith only [hk0H]
  have hwidth : Hamp-k0=2*d := by dsimp only [d,k1];ring
  let ρ (j : ℕ) : ℝ := R/2+R*g/(2 : ℝ)^j
  let l (j : ℕ) : ℝ := k1-d/(2 : ℝ)^j
  let Norm0 : ℝ := ((2*R)^(m+1))⁻¹
  let Y (j : ℕ) : ℝ := Norm0*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (ball z (ρ j)∩{x | l j*μ<wkpBaseCoordinateCLM N x})
  have hNorm0 : 0<Norm0 := by dsimp only [Norm0];positivity
  have hρ0 : ρ 0=R := by simp [ρ,g];ring
  have hl0 : l 0=k0 := by simp [l,d]
  have hρr (j : ℕ) : R/2<ρ j :=
    lt_add_of_pos_right _ (div_pos (mul_pos hR hg) (by positivity))
  have hρR (j : ℕ) : ρ j≤R := by
    have hp : (1 : ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self (mul_nonneg hR.le hg.le) hp
    dsimp only [ρ,g] at *
    linarith
  have hρgap (j : ℕ) : ρ j-ρ (j+1)=R*(g/(2 : ℝ)^(j+1)) := by
    dsimp only [ρ]
    rw [pow_succ]
    field_simp
    ring
  have hratio (j : ℕ) : R/(ρ j-ρ (j+1))=1/(g/(2 : ℝ)^(j+1)) := by
    rw [hρgap]
    field_simp [hR.ne',hg.ne']
  have hlgap (j : ℕ) : l (j+1)-l j=d/(2 : ℝ)^(j+1) := by
    dsimp only [l]
    rw [pow_succ]
    field_simp
    ring
  have hρlt (j : ℕ) : ρ (j+1)<ρ j :=
    sub_pos.mp ((hρgap j).symm ▸ mul_pos hR (div_pos hg (by positivity)))
  have hllt (j : ℕ) : l j<l (j+1) :=
    sub_pos.mp ((hlgap j).symm ▸ div_pos hd (by positivity))
  have hlLower (j : ℕ) : k0≤l j := by
    have hp : (1 : ℝ)≤2^j := one_le_pow₀ (by norm_num)
    have hh := div_le_self hd.le hp
    dsimp only [l,d] at *
    linarith
  have hlUpper (j : ℕ) : l j≤k1 := by
    dsimp only [l]
    linarith [div_nonneg hd.le (by positivity : 0≤(2 : ℝ)^j)]
  have hY (j : ℕ) : 0≤Y j := by dsimp only [Y];positivity
  have hY0 : Y 0≤δ := by simpa only [Y,Norm0,hρ0,hl0] using hsmall
  have hstep (j : ℕ) : Y (j+1) ≤
      ((4*C)*(1+1/(g/(2 : ℝ)^(j+1))^2)/(1/(2 : ℝ)^(j+1))^2)^t*(Y j)^t := by
    have hh := hball Hamp k0 hak0 hk0H b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH
      J CJ Q S A Bmat GQ GS hsys ell hl z hz R hR hRgap hBall hdatum
      hupper hzero hNupper
      (ρ (j+1)) (ρ j) (l j) (l (j+1))
      ((by positivity : 0 < R/2).trans (hρr _)) (hρlt j) (hρR j)
      (hlLower j) (hllt j) ((hlUpper (j+1)).trans hk1H)
    have hcoeff :
        C*(Hamp-k0)^2*(1+(R/(ρ j-ρ (j+1)))^2)/(l (j+1)-l j)^2 =
          (4*C)*(1+1/(g/(2 : ℝ)^(j+1))^2)/(1/(2 : ℝ)^(j+1))^2 := by
      rw [hratio,hlgap,hwidth]
      field_simp [hd.ne',hg.ne']
      <;> ring
    simpa only [Y,Norm0,t,hcoeff,one_div_pow] using hh
  have hlim := hIteration Y hY hY0 hstep
  let E := ball z (R/2)∩{x | k1*μ<wkpBaseCoordinateCLM N x}
  have hEfin : domainMeasure (m+1) (HalfSpace.upper (m+1)) E≠(⊤ : ENNReal) :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hle (j : ℕ) : Norm0*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E≤Y j := by
    have hset : E⊆ball z (ρ j)∩{x | l j*μ<wkpBaseCoordinateCLM N x} := by
      intro x hx
      exact ⟨ball_subset_ball (hρr j).le hx.1,(mul_le_mul_of_nonneg_right (hlUpper j) hμ.le).trans_lt hx.2⟩
    have hfin : domainMeasure (m+1) (HalfSpace.upper (m+1))
        (ball z (ρ j)∩{x | l j*μ<wkpBaseCoordinateCLM N x})≠(⊤ : ENNReal) :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hset)) hNorm0.le
  have hEprod : Norm0*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) (by positivity)
  have hEreal : (domainMeasure (m+1) (HalfSpace.upper (m+1))).real E=0 :=
    (mul_eq_zero.mp hEprod).resolve_left hNorm0.ne'
  have hEzero : domainMeasure (m+1) (HalfSpace.upper (m+1)) E=0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hEreal).resolve_right hEfin
  apply ae_iff.mpr
  have hbad : {x | ¬(x∈ball z (R/2) → wkpBaseCoordinateCLM N x≤k1*μ)}=E := by
    ext x
    simp only [mem_setOf_eq,not_imp,not_le,E,mem_inter_iff]
  rw [hbad]
  exact hEzero

end WeightedCalderon.CriticalRegularity
