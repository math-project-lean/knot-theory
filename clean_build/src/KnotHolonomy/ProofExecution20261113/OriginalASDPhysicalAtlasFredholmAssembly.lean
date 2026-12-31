import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set Function Filter ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace Topology MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

universe u v w z s t

def actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_squareExpected : Prop :=
    ∀ (M : Type u) (N : Type v) [MeasurableSpace M] [MeasurableSpace N]
      (μ : Measure M) (ν : Measure N)
      (F : Type w) (G : Type z)
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
    ∀ (e : N → M), MeasurableEmbedding e →
      MeasurePreserving e ν (μ.restrict (range e)) →
    ∀ (χ : M → ℝ), Measurable χ → (∀ x, |χ x| ≤ 1) →
      (∀ x ∉ range e, χ x = 0) →
    ∀ (B : N → F →L[ℝ] G) (C : N → G →L[ℝ] F)
      (b c : ℝ), 0 ≤ b → 0 ≤ c →
      AEStronglyMeasurable B ν → AEStronglyMeasurable C ν →
      (∀ᵐ x ∂ν, ‖B x‖ ≤ b ∧ ‖C x‖ ≤ c ∧
        (C x).comp (B x) = ContinuousLinearMap.id ℝ F ∧
        (B x).comp (C x) = ContinuousLinearMap.id ℝ G) →
    let X := Lp F 2 μ;
    let Y := Lp G 2 ν;
    ∃ (read : X →L[ℝ] Y) (ret : Y →L[ℝ] X)
      (sqX : X →L[ℝ] X) (sqY : Y →L[ℝ] Y),
      ‖read‖ ≤ b ∧ ‖ret‖ ≤ c ∧ ‖sqX‖ ≤ 1 ∧ ‖sqY‖ ≤ 1 ∧
      (∀ f : X, (fun x => read f x) =ᵐ[ν] fun x => χ (e x) • B x (f (e x))) ∧
      (∀ g : Y, (fun x => ret g (e x)) =ᵐ[ν] fun x => χ (e x) • C x (g x)) ∧
      (∀ g : Y, (fun x => ret g x) =ᵐ[μ.restrict (range e)ᶜ] 0) ∧
      (∀ f : X, (fun x => sqX f x) =ᵐ[μ] fun x => (χ x ^ 2) • f x) ∧
      (∀ g : Y, (fun x => sqY g x) =ᵐ[ν] fun x => (χ (e x) ^ 2) • g x) ∧
      ret.comp read = sqX ∧ read.comp ret = sqY

def actual_cutoff_chain_rule_lifts_coordinate_maps_on_closed_weak_graphsExpected : Prop :=
    ∀ (H : Type u) (J : Type v) (Hc : Type w) (Jc : Type z)
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      [NormedAddCommGroup J] [NormedSpace ℝ J]
      [NormedAddCommGroup Hc] [NormedSpace ℝ Hc]
      [NormedAddCommGroup Jc] [NormedSpace ℝ Jc],
    ∀ (X : ClosedSubmodule ℝ (H × J)) (Xc : ClosedSubmodule ℝ (Hc × Jc))
      (core : Set X) (corec : Set Xc),
      Dense core → Dense corec →
    ∀ (read : H →L[ℝ] Hc) (ret : Hc →L[ℝ] H)
      (readDeriv : J →L[ℝ] Jc) (retDeriv : Jc →L[ℝ] J)
      (readCut : H →L[ℝ] Jc) (retCut : Hc →L[ℝ] J)
      (square : H →L[ℝ] H) (squarec : Hc →L[ℝ] Hc),
      ret.comp read = square → read.comp ret = squarec →
      (∀ u : X, u ∈ core →
        (read (u : H × J).1, readDeriv (u : H × J).2 + readCut (u : H × J).1) ∈ Xc.toSubmodule) →
      (∀ v : Xc, v ∈ corec →
        (ret (v : Hc × Jc).1, retDeriv (v : Hc × Jc).2 + retCut (v : Hc × Jc).1) ∈ X.toSubmodule) →
    ∃ (readGraph : X →L[ℝ] Xc) (retGraph : Xc →L[ℝ] X),
      (∀ u : X, (readGraph u : Hc × Jc) =
        (read (u : H × J).1, readDeriv (u : H × J).2 + readCut (u : H × J).1)) ∧
      (∀ v : Xc, (retGraph v : H × J) =
        (ret (v : Hc × Jc).1, retDeriv (v : Hc × Jc).2 + retCut (v : Hc × Jc).1)) ∧
      (∀ u : X, (retGraph (readGraph u) : H × J).1 = square (u : H × J).1) ∧
      (∀ v : Xc, (readGraph (retGraph v) : Hc × Jc).1 = squarec (v : Hc × Jc).1) ∧
      (Function.Injective (fun u : X => (u : H × J).1) →
        ∀ S : X →L[ℝ] X, (∀ u : X, (S u : H × J).1 = square (u : H × J).1) →
          retGraph.comp readGraph = S)

def assembled_native_body_and_two_end_slots_have_the_exact_global_fredholm_defectsExpected : Prop :=
    ∀ (X : Type u) (Y : Type v) (H : Type w) (q : ℕ)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup H] [NormedSpace ℝ H],
    let I := Fin q ⊕ Bool;
    ∀ (XL YL Z : I → Type z)
      [∀ i, NormedAddCommGroup (XL i)] [∀ i, NormedSpace ℝ (XL i)]
      [∀ i, NormedAddCommGroup (YL i)] [∀ i, NormedSpace ℝ (YL i)]
      [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)],
    ∀ (Xw : Type s) (Yw : Type t)
      [NormedAddCommGroup Xw] [NormedSpace ℝ Xw] [CompleteSpace Xw]
      [NormedAddCommGroup Yw] [NormedSpace ℝ Yw] [CompleteSpace Yw],
    ∀ (SX : X ≃L[ℝ] Xw) (TY : Y ≃L[ℝ] Yw) (value : X →L[ℝ] H)
      (core : Set X) (coreL : (i : I) → Set (XL i)),
      Function.Injective value → Dense core → (∀ i, Dense (coreL i)) →
    ∀ (P₀ C : X →L[ℝ] Y) (P : (i : I) → XL i →L[ℝ] YL i)
      (sIn : (i : I) → X →L[ℝ] XL i) (sOut : (i : I) → XL i →L[ℝ] X)
      (tIn : (i : I) → Y →L[ℝ] YL i) (tOut : (i : I) → YL i →L[ℝ] Y)
      (ms : I → H →L[ℝ] H) (mt : I → Y →L[ℝ] Y)
      (A B : (i : I) → YL i →L[ℝ] XL i)
      (Jg : (i : I) → X →L[ℝ] Z i) (Jh : (i : I) → XL i →L[ℝ] Z i)
      (Dg : (i : I) → Z i →L[ℝ] YL i) (Dh : (i : I) → Z i →L[ℝ] Y),
      (∀ u ∈ core, (∑ i : I, ms i (value u)) = value u) →
      (∀ f : Y, (∑ i : I, mt i f) = f) →
      (∀ i u, u ∈ core → value (sOut i (sIn i u)) = ms i (value u)) →
      (∀ i f, tOut i (tIn i f) = mt i f) →
      (∀ i u, u ∈ core → tIn i (P₀ u) = P i (sIn i u) - Dg i (Jg i u)) →
      (∀ i v, v ∈ coreL i → P₀ (sOut i v) = tOut i (P i v) + Dh i (Jh i v)) →
      (∀ i, IsCompactOperator (Jg i : X → Z i) ∧ IsCompactOperator (Jh i : XL i → Z i)) →
      IsCompactOperator (C : X → Y) →
    let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (A i).comp (P i);
    let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (P i).comp (B i);
      (∀ j : Fin q, IsCompactOperator (EX (.inl j) : XL (.inl j) → XL (.inl j)) ∧
        IsCompactOperator (EY (.inl j) : YL (.inl j) → YL (.inl j))) →
      (∀ b : Bool, A (.inr b) = B (.inr b) ∧
        (A (.inr b)).comp (P (.inr b)) = ContinuousLinearMap.id ℝ (XL (.inr b)) ∧
        (P (.inr b)).comp (B (.inr b)) = ContinuousLinearMap.id ℝ (YL (.inr b))) →
    let Ag := ∑ i : I, (sOut i).comp ((A i).comp (tIn i));
    let Bg := ∑ i : I, (sOut i).comp ((B i).comp (tIn i));
    let Q := P₀ + C;
    let DX := ContinuousLinearMap.id ℝ X - Ag.comp Q;
    let DY := ContinuousLinearMap.id ℝ Y - Q.comp Bg;
    let Qw := TY.toContinuousLinearMap.comp (Q.comp SX.symm.toContinuousLinearMap);
    let Aw := SX.toContinuousLinearMap.comp (Ag.comp TY.symm.toContinuousLinearMap);
    let Bw := SX.toContinuousLinearMap.comp (Bg.comp TY.symm.toContinuousLinearMap);
      DX = (∑ i : I, ((sOut i).comp ((EX i).comp (sIn i)) +
        (sOut i).comp ((A i).comp ((Dg i).comp (Jg i))))) - Ag.comp C ∧
      DY = (∑ i : I, ((tOut i).comp ((EY i).comp (tIn i)) -
        ((Dh i).comp (Jh i)).comp ((B i).comp (tIn i)))) - C.comp Bg ∧
      IsCompactOperator (DX : X → X) ∧ IsCompactOperator (DY : Y → Y) ∧
      Q.IsFredholm ∧ Qw.IsFredholm ∧ Q.index = Qw.index ∧
      IsCompactOperator ((ContinuousLinearMap.id ℝ Xw - Aw.comp Qw : Xw →L[ℝ] Xw) : Xw → Xw) ∧
      IsCompactOperator ((ContinuousLinearMap.id ℝ Yw - Qw.comp Bw : Yw →L[ℝ] Yw) : Yw → Yw)

def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY23:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY23_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
run_cmd recordBoundary "BEGIN"

run_cmd recordBoundary "L2_BEGIN"

private theorem operator_multiplier {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E → F →L[ℝ] G) (hQ : AEStronglyMeasurable Q μ)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ᵐ x ∂μ, ‖Q x‖ ≤ b) :
    ∃ T : Lp F 2 μ →L[ℝ] Lp G 2 μ, ‖T‖ ≤ b ∧
      ∀ f, (fun x => T f x) =ᵐ[μ] fun x => Q x (f x) := by
  have hm (f : Lp F 2 μ) : MemLp (fun x => Q x (f x)) 2 μ :=
    (Lp.memLp f).of_le_mul
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.comp_aestronglyMeasurable
        (hQ.prodMk (Lp.aestronglyMeasurable f)))
      (hbound.mono fun x hx => ((Q x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  let m := fun f : Lp F 2 μ => (hm f).toLp _
  have hv (f : Lp F 2 μ) : (fun x => m f x) =ᵐ[μ] fun x => Q x (f x) := (hm f).coeFn_toLp
  let T : Lp F 2 μ →ₗ[ℝ] Lp G 2 μ := {
    toFun := m
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hv (f+g), hv f, hv g, Lp.coeFn_add f g, Lp.coeFn_add (m f) (m g)]
        with x h1 h2 h3 h4 h5
      change m (f+g) x = (m f + m g) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,map_add,h2,h3]
    map_smul' := by
      intro a f
      apply Lp.ext
      filter_upwards [hv (a • f), hv f, Lp.coeFn_smul a f, Lp.coeFn_smul a (m f)]
        with x h1 h2 h3 h4
      change m (a • f) x = (a • m f) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,map_smul,h2] }
  have hn (f : Lp F 2 μ) : ‖T f‖ ≤ b * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv f,hbound] with x hx hb'
    rw [show T f x = m f x from rfl,hx]
    exact ((Q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  exact ⟨T.mkContinuous b hn,T.mkContinuous_norm_le hb hn,hv⟩

private theorem coordinate_transport {M N F : Type*} [MeasurableSpace M] [MeasurableSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure M) (ν : Measure N) (e : N → M) (he : MeasurableEmbedding e)
    (hp : MeasurePreserving e ν (μ.restrict (range e))) :
    ∃ (pull : Lp F 2 μ →L[ℝ] Lp F 2 ν) (push : Lp F 2 ν →L[ℝ] Lp F 2 μ),
      ‖pull‖ ≤ 1 ∧ ‖push‖ ≤ 1 ∧
      (∀ f, (fun x => pull f x) =ᵐ[ν] fun x => f (e x)) ∧
      (∀ g, (fun x => push g (e x)) =ᵐ[ν] fun x => g x) ∧
      (∀ g, (fun x => push g x) =ᵐ[μ.restrict (range e)ᶜ] 0) := by
  classical
  have hs := he.measurableSet_range
  have pull_mem (f : Lp F 2 μ) : MemLp (fun x => f (e x)) 2 ν :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).comp_measurePreserving hp
  let pf := fun f : Lp F 2 μ => (pull_mem f).toLp _
  have pv (f : Lp F 2 μ) : (fun x => pf f x) =ᵐ[ν] fun x => f (e x) := (pull_mem f).coeFn_toLp
  have pull_ae {f g : M → F} (h : f =ᵐ[μ] g) : (fun x => f (e x)) =ᵐ[ν] fun x => g (e x) :=
    hp.quasiMeasurePreserving.ae_eq_comp (h.filter_mono (ae_mono Measure.restrict_le_self))
  let pl : Lp F 2 μ →ₗ[ℝ] Lp F 2 ν := {
    toFun := pf
    map_add' := by
      intro f g; apply Lp.ext
      filter_upwards [pv (f+g),pv f,pv g,pull_ae (Lp.coeFn_add f g),Lp.coeFn_add (pf f) (pf g)]
        with x h1 h2 h3 h4 h5
      change pf (f+g) x = (pf f + pf g) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,h2,h3]
    map_smul' := by
      intro a f; apply Lp.ext
      filter_upwards [pv (a • f),pv f,pull_ae (Lp.coeFn_smul a f),Lp.coeFn_smul a (pf f)]
        with x h1 h2 h3 h4
      change pf (a • f) x = (a • pf f) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,h2] }
  have pn (f : Lp F 2 μ) : ‖pl f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    change ‖(pull_mem f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    have heq := he.eLpNorm_map_measure (g := (f : M → F)) (p := 2) (μ := ν)
    rw [hp.map_eq] at heq
    exact heq.ge.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  let ex := fun g : Lp F 2 ν => Function.extend e (g : N → F) 0
  have ex_in (g : Lp F 2 ν) (x : N) : ex g (e x) = g x := he.injective.extend_apply _ _ x
  have ex_out (g : Lp F 2 ν) (x : M) (hx : x ∉ range e) : ex g x = 0 :=
    Function.extend_apply' _ _ _ hx
  have ex_ind (g : Lp F 2 ν) : (range e).indicator (ex g) = ex g := by
    funext x; by_cases hx : x ∈ range e
    · simp [hx]
    · simp [hx,ex_out g x hx]
  have ex_mem (g : Lp F 2 ν) : MemLp (ex g) 2 μ := by
    rw [← ex_ind g, memLp_indicator_iff_restrict hs, ← hp.map_eq, he.memLp_map_measure_iff]
    simpa only [Function.comp_def,ex_in] using Lp.memLp g
  let ef := fun g : Lp F 2 ν => (ex_mem g).toLp _
  have ev (g : Lp F 2 ν) : (fun x => ef g x) =ᵐ[μ] ex g := (ex_mem g).coeFn_toLp
  have ein (g : Lp F 2 ν) : (fun x => ef g (e x)) =ᵐ[ν] fun x => g x := by
    simpa only [ex_in] using pull_ae (ev g)
  have eout (g : Lp F 2 ν) : (fun x => ef g x) =ᵐ[μ.restrict (range e)ᶜ] 0 := by
    filter_upwards [(ev g).filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem hs.compl] with x hx hx'
    exact hx.trans (ex_out g x hx')
  have split_ae {a b : M → F} (hi : (fun x => a (e x)) =ᵐ[ν] fun x => b (e x))
      (ho : a =ᵐ[μ.restrict (range e)ᶜ] b) : a =ᵐ[μ] b := by
    apply ae_of_ae_restrict_of_ae_restrict_compl (range e) _ ho
    rw [← hp.map_eq]
    exact he.ae_map_iff.mpr hi
  let el : Lp F 2 ν →ₗ[ℝ] Lp F 2 μ := {
    toFun := ef
    map_add' := by
      intro f g; apply Lp.ext; apply split_ae
      · filter_upwards [ein (f+g),ein f,ein g,Lp.coeFn_add f g,pull_ae (Lp.coeFn_add (ef f) (ef g))]
          with x h1 h2 h3 h4 h5
        change ef (f+g) (e x) = (ef f + ef g) (e x)
        simpa only [Pi.add_apply,h1,h2,h3,h4] using h5.symm
      · filter_upwards [eout (f+g),eout f,eout g,
          (Lp.coeFn_add (ef f) (ef g)).filter_mono (ae_mono Measure.restrict_le_self)] with x h1 h2 h3 h4
        change ef (f+g) x = (ef f + ef g) x
        simp_all only [Pi.zero_apply,Pi.add_apply,add_zero]
    map_smul' := by
      intro a f; apply Lp.ext; apply split_ae
      · filter_upwards [ein (a • f),ein f,Lp.coeFn_smul a f,pull_ae (Lp.coeFn_smul a (ef f))] with x h1 h2 h3 h4
        change ef (a • f) (e x) = (a • ef f) (e x)
        simpa only [Pi.smul_apply,h1,h2,h3] using h4.symm
      · filter_upwards [eout (a • f),eout f,
          (Lp.coeFn_smul a (ef f)).filter_mono (ae_mono Measure.restrict_le_self)] with x h1 h2 h3
        change ef (a • f) x = (a • ef f) x
        simp_all only [Pi.zero_apply,Pi.smul_apply,smul_zero] }
  have en (g : Lp F 2 ν) : ‖el g‖ ≤ 1 * ‖g‖ := by
    rw [one_mul]
    change ‖(ex_mem g).toLp _‖ ≤ ‖g‖
    rw [Lp.norm_toLp,Lp.norm_def]
    apply le_of_eq
    congr 1
    rw [← ex_ind g,eLpNorm_indicator_eq_eLpNorm_restrict hs,← hp.map_eq,he.eLpNorm_map_measure]
    simp only [Function.comp_def,ex_in]
  exact ⟨pl.mkContinuous 1 pn,el.mkContinuous 1 en,
    pl.mkContinuous_norm_le zero_le_one pn,el.mkContinuous_norm_le zero_le_one en,pv,ein,eout⟩

theorem actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_square :
    actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_squareExpected.{u,v,w,z} := by
  intro M N _ _ μ ν F G _ _ _ _ _ _ e he hp χ hχ hbχ hsupp B C b c hb hc hB hC hBC X Y
  obtain ⟨pull,push,hpull,hpush,hpv,heiv,heov⟩ := coordinate_transport (F := F) μ ν e he hp
  have hχe : Measurable (fun x => χ (e x)) := hχ.comp he.measurable
  have hboundB : ∀ᵐ x ∂ν, ‖χ (e x) • B x‖ ≤ b := by
    filter_upwards [hBC] with x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbχ _)).trans hx.1
  have hboundC : ∀ᵐ x ∂ν, ‖χ (e x) • C x‖ ≤ c := by
    filter_upwards [hBC] with x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbχ _)).trans hx.2.1
  obtain ⟨MB,hMB,hMBv⟩ := operator_multiplier ν (fun x => χ (e x) • B x)
    (hχe.aestronglyMeasurable.smul hB) b hb hboundB
  obtain ⟨MC,hMC,hMCv⟩ := operator_multiplier ν (fun x => χ (e x) • C x)
    (hχe.aestronglyMeasurable.smul hC) c hc hboundC
  have square_bound (x : M) : ‖χ x ^ 2 • ContinuousLinearMap.id ℝ F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,one_mul,norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [abs_pow,pow_two,abs_mul] using mul_le_one₀ (hbχ x) (abs_nonneg (χ x)) (hbχ x)
  obtain ⟨sqX,hsqX,hsqXv⟩ := operator_multiplier μ (fun x => χ x ^ 2 • ContinuousLinearMap.id ℝ F)
    ((hχ.pow_const 2).aestronglyMeasurable.smul aestronglyMeasurable_const) 1 zero_le_one
    (Eventually.of_forall square_bound)
  have square_bound_G (x : N) : ‖χ (e x) ^ 2 • ContinuousLinearMap.id ℝ G‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,one_mul,norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [abs_pow,pow_two,abs_mul] using mul_le_one₀ (hbχ (e x)) (abs_nonneg (χ (e x))) (hbχ (e x))
  obtain ⟨sqY,hsqY,hsqYv⟩ := operator_multiplier ν (fun x => χ (e x) ^ 2 • ContinuousLinearMap.id ℝ G)
    ((hχe.pow_const 2).aestronglyMeasurable.smul aestronglyMeasurable_const) 1 zero_le_one
    (Eventually.of_forall square_bound_G)
  let read := MB.comp pull
  let ret := push.comp MC
  have rv (f : X) : (fun x => read f x) =ᵐ[ν] fun x => χ (e x) • B x (f (e x)) := by
    filter_upwards [hMBv (pull f), hpv f] with x h1 h2
    change MB (pull f) x = _
    simp only [h1,h2,ContinuousLinearMap.smul_apply]
  have tv (g : Y) : (fun x => ret g (e x)) =ᵐ[ν] fun x => χ (e x) • C x (g x) := by
    filter_upwards [heiv (MC g),hMCv g] with x h1 h2
    exact h1.trans h2
  have outv (g : Y) : (fun x => ret g x) =ᵐ[μ.restrict (range e)ᶜ] 0 := heov (MC g)
  have xv (f : X) : (fun x => sqX f x) =ᵐ[μ] fun x => χ x ^ 2 • f x := hsqXv f
  have yv (g : Y) : (fun x => sqY g x) =ᵐ[ν] fun x => χ (e x) ^ 2 • g x := hsqYv g
  refine ⟨read,ret,sqX,sqY,?_,?_,hsqX,hsqY,rv,tv,outv,xv,yv,?_,?_⟩
  · exact (MB.opNorm_comp_le pull).trans ((mul_le_mul hMB hpull (norm_nonneg _) hb).trans_eq (mul_one b))
  · exact (push.opNorm_comp_le MC).trans ((mul_le_mul hpush hMC (norm_nonneg _) zero_le_one).trans_eq (one_mul c))
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    apply ae_of_ae_restrict_of_ae_restrict_compl (range e)
    · rw [← hp.map_eq]
      apply he.ae_map_iff.mpr
      have hxe := hp.quasiMeasurePreserving.ae_eq_comp ((xv f).filter_mono (ae_mono Measure.restrict_le_self))
      filter_upwards [tv (read f),rv f,hxe,hBC] with x h1 h2 h3 h4
      change ret (read f) (e x) = sqX f (e x)
      dsimp only [Function.comp_def] at h3
      rw [h1,h2,h3,map_smul,smul_smul]
      have hCB := congrArg (fun T : F →L[ℝ] F => T (f (e x))) h4.2.2.1
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,pow_two] using
        congrArg (fun v => (χ (e x) * χ (e x)) • v) hCB
    · filter_upwards [outv (read f),(xv f).filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem he.measurableSet_range.compl] with x h1 h2 h3
      change ret (read f) x = sqX f x
      simp [h1,h2,hsupp x h3]
  · apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    filter_upwards [rv (ret g),tv g,yv g,hBC] with x h1 h2 h3 h4
    change read (ret g) x = sqY g x
    rw [h1,h2,h3,map_smul,smul_smul]
    have hBC' := congrArg (fun T : G →L[ℝ] G => T (g x)) h4.2.2.2
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,pow_two] using
      congrArg (fun v => (χ (e x) * χ (e x)) • v) hBC'


run_cmd recordBoundary "GRAPH_BEGIN"

theorem actual_cutoff_chain_rule_lifts_coordinate_maps_on_closed_weak_graphs :
    actual_cutoff_chain_rule_lifts_coordinate_maps_on_closed_weak_graphsExpected.{u,v,w,z} := by
  intro H J Hc Jc _ _ _ _ _ _ _ _ X Xc core corec hd hdc
    read ret rd td rc tc square squarec hr ht hcore hcorec
  let L : X →L[ℝ] Hc × Jc :=
    (read.comp ((ContinuousLinearMap.fst ℝ H J).comp X.subtypeL)).prod
      ((rd.comp ((ContinuousLinearMap.snd ℝ H J).comp X.subtypeL)) +
        rc.comp ((ContinuousLinearMap.fst ℝ H J).comp X.subtypeL))
  let R : Xc →L[ℝ] H × J :=
    (ret.comp ((ContinuousLinearMap.fst ℝ Hc Jc).comp Xc.subtypeL)).prod
      ((td.comp ((ContinuousLinearMap.snd ℝ Hc Jc).comp Xc.subtypeL)) +
        tc.comp ((ContinuousLinearMap.fst ℝ Hc Jc).comp Xc.subtypeL))
  have hL : ∀ x, L x ∈ Xc.toSubmodule := by
    have hclosed : IsClosed {x : X | L x ∈ Xc.toSubmodule} :=
      Xc.isClosed.preimage L.continuous
    exact fun x => hclosed.closure_subset_iff.mpr hcore (hd.closure_eq ▸ Set.mem_univ x)
  have hR : ∀ x, R x ∈ X.toSubmodule := by
    have hclosed : IsClosed {x : Xc | R x ∈ X.toSubmodule} :=
      X.isClosed.preimage R.continuous
    exact fun x => hclosed.closure_subset_iff.mpr hcorec (hdc.closure_eq ▸ Set.mem_univ x)
  let LG : X →L[ℝ] Xc := L.codRestrict Xc.toSubmodule hL
  let RG : Xc →L[ℝ] X := R.codRestrict X.toSubmodule hR
  have hval (x : X) : (RG (LG x) : H × J).1 = square (x : H × J).1 :=
    congrArg (fun f : H →L[ℝ] H => f (x : H × J).1) hr
  refine ⟨LG, RG, fun _ => rfl, fun _ => rfl, hval, ?_, ?_⟩
  · intro x
    exact congrArg (fun f : Hc →L[ℝ] Hc => f (x : Hc × Jc).1) ht
  · intro hinj S hS
    apply ContinuousLinearMap.ext
    intro x
    exact hinj ((hval x).trans (hS x).symm)


run_cmd recordBoundary "GLOBAL_BEGIN"

theorem assembled_native_body_and_two_end_slots_have_the_exact_global_fredholm_defects :
    assembled_native_body_and_two_end_slots_have_the_exact_global_fredholm_defectsExpected.{u,v,w,z,s,t} := by
  intro X Y H q _ _ _ _ _ _ _ _ I XL YL Z _ _ _ _ _ _ Xw Yw _ _ _ _ _ _
    SX TY value core coreL hinj hd hdl P₀ C P sIn sOut tIn tOut ms mt A B Jg Jh Dg Dh
    hms hmt hs ht hread hret hJ hC EX EY hbody hend Ag Bg Q DX DY Qw Aw Bw
  have hsource : (∑ i : I, (sOut i).comp (sIn i)) = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
    intro x hx
    apply hinj
    simpa only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sum, hs _ _ hx] using hms x hx
  have htarget : (∑ i : I, (tOut i).comp (tIn i)) = ContinuousLinearMap.id ℝ Y := by
    ext f
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ht] using hmt f
  have hr (i : I) : (tIn i).comp P₀ = (P i).comp (sIn i) - (Dg i).comp (Jg i) := by
    apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
    intro x hx
    exact hread i x hx
  have ht' (i : I) : P₀.comp (sOut i) = (tOut i).comp (P i) + (Dh i).comp (Jh i) := by
    apply ContinuousLinearMap.ext_on ((hdl i).mono Submodule.subset_span)
    intro x hx
    exact hret i x hx
  have hE (i : I) : IsCompactOperator (EX i : XL i → XL i) ∧
      IsCompactOperator (EY i : YL i → YL i) := by
    cases i with
    | inl j => exact hbody j
    | inr b =>
      have hx : EX (.inr b) = 0 := by dsimp only [EX]; rw [(hend b).2.1, sub_self]
      have hy : EY (.inr b) = 0 := by dsimp only [EY]; rw [(hend b).2.2, sub_self]
      rw [hx, hy]
      exact ⟨isCompactOperator_zero, isCompactOperator_zero⟩
  obtain ⟨hDX,hDY,hK,hL⟩ :=
    OriginalASDParametrixGlobalGluing.original_finite_body_and_two_end_parametrices_glue_with_exact_compact_errors
      X Y I XL YL P₀ C P sIn sOut tIn tOut A B
      (fun i => (Dg i).comp (Jg i)) (fun i => (Dh i).comp (Jh i))
      hsource htarget hr ht' (fun i => ⟨(hJ i).1.clm_comp (Dg i), (hJ i).2.clm_comp (Dh i)⟩) hC hE
  exact ⟨hDX,hDY,hK,hL,
    OriginalASDParametrixGlobalGluing.same_global_real_asd_parametrices_supply_fredholm_and_weighted_index
      X Y Xw Yw Q Ag Bg SX TY hK hL⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
