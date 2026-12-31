import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedEndJetsHaveTheirSameWeightedCutoffErrors

private def expectedType : Prop :=
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma],
  let act := fun (h : Gamma) (f : E → A) (x : E) => h.val.2 (f (h.val.1.symm x));
  let mix := fun (h : Gamma) (k : ℕ) (i a : Fin k → Fin 4) =>
    ∏ j : Fin k, (h.val.1.symm (d (i j))).ofLp (a j);
  let avg := fun (f : E → A) (x : E) =>
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x;
  ∀ (radius : ℝ), 0 < radius → Metric.closedBall (0 : E) radius ⊆ openBox →
    let B := Metric.ball (0 : E) radius;
    let μ := vol.restrict B;
    ∀ (split : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let axis := {x : E | (WithLp.ofLp (split x)).2 = 0};
    ∀ (Q : Set E), IsCompact Q → Q ⊆ B →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
    ∀ (ρ : E → ℝ), Measurable ρ → ContDiffOn ℝ ∞ ρ B →
      ContinuousOn ρ (Metric.closedBall (0 : E) radius) →
      (∀ x ∈ Metric.closedBall (0 : E) radius, 0 < ρ x) →
      (∀ h : Gamma, ∀ x ∈ B, ρ (h.val.1 x) = ρ x) →
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x));
    let δphys := fun (v : E → A) (i : Fin 4) x =>
      δ v i x + ((fderiv ℝ ρ x (d i)) / ρ x) • v x;
    let Weak := fun (M : Measure E) (D : (E → A) → Fin 4 → E → A) (U : Set E)
        (m : ℕ) (jets : List (Fin 4) → Lp A 2 M) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test U v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂M) =
          -(∫ x : E, inner ℝ (jets word x) (D v i x) ∂M);
    let W := fun k : ℕ => Fin k → Fin 4;
    let w₀ : W 0 := fun i => Fin.elim0 i;
    ∀ (U : Set E), IsOpen U → Metric.closedBall (0 : E) radius ⊆ U →
    ∀ (C : Fin 4 → E → A →L[ℝ] A) (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (C i) U) → ContDiffOn ℝ ∞ Γ U →
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (x : E) =>
        C i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ x i (w l) j • u (Function.update w l j);
      ∀ (m : ℕ) (T : ∀ k : ℕ, W k → Lp A 2 phys),
        (∀ h : Gamma, act h (fun x : E => T 0 w₀ x) =ᵐ[phys] fun x => T 0 w₀ x) →
        (∀ (k : ℕ), k < m → ∀ (i : Fin 4) (w : W k) (v : E → A), Test (B \ axis) v →
          (∫ x : E, inner ℝ (T (k+1) (Fin.cons i w) x) (v x) ∂phys) =
            -(∫ x : E, inner ℝ (T k w x) (δphys v i x) ∂phys) +
              (∫ x : E, inner ℝ (correction k i w (fun a => T k a x) x) (v x) ∂phys)) →
        4 ≤ m →
        (∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < radius ∧ Q = Metric.closedBall (0 : E) r₀) →
        let V := SU2Model;
        let X := ASDWeightedGauge.EndModel;
        let op := ASDAdjoint.FrobeniusEnd.toEnd V;
        let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
        let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
        let SU := fun a : X =>
          (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
          ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
        let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
          ofOp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((op a).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap));
        ∀ (decode : A ≃L[ℝ] X) (deck : Gamma → V ≃ₗᵢ[ℂ] V),
          (∀ h, SU (ofOp (deck h).toContinuousLinearEquiv.toContinuousLinearMap)) →
          (∀ h a, decode (h.val.2 a) = conj (deck h) (decode a)) →
          (∀ᵐ x ∂phys.restrict Q, SU (decode (T 0 w₀ x))) →
          ∃ (Dcov : ∀ k : ℕ, (E → A) → W k → E → A),
            (∀ v, Dcov 0 v w₀ = v) ∧
            (∀ (k : ℕ) (v : E → A) (i : Fin 4) (w : W k) (x : E),
              Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
                correction k i w (fun a => Dcov k v a x) x) ∧
            ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ),
              ContDiff ℝ ∞ R ∧
              (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
              ∃ (Kc : Set E) (raw normalized : ℕ → E → A) (u : E → A) (n₀ : ℕ),
                IsCompact Kc ∧ Kc ⊆ B ∧
                (∀ n, ContDiff ℝ ∞ (raw n) ∧ HasCompactSupport (raw n) ∧ tsupport (raw n) ⊆ Kc ∧
                  ∀ h : Gamma, act h (raw n) = raw n) ∧
                (∀ n, normalized n = fun x => decode.symm (R (decode (raw n x)))) ∧
                (∀ n, ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
                  tsupport (normalized n) ⊆ Kc ∧ ∀ h : Gamma, act h (normalized n) = normalized n) ∧
                Continuous u ∧ TendstoUniformly raw u atTop ∧
                (∀ h : Gamma, act h u = u) ∧
                ((fun x : E => u x) =ᵐ[phys.restrict Q] fun x => T 0 w₀ x) ∧
                (∀ x ∈ Q, SU (decode (u x))) ∧
                (∀ n ≥ n₀, ∀ x ∈ Q, SU (decode (normalized n x))) ∧
                TendstoUniformlyOn normalized u atTop Q ∧
                ∃ (ordinary : List (Fin 4) → Lp A 2 phys)
                  (rawOrd : List (Fin 4) → ℕ → Lp A 2 phys)
                  (actual : ∀ k : ℕ, W k → Lp A 2 phys)
                  (normNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                  (∀ word, word.length ≤ m →
                    (∀ n, (fun x : E => rawOrd word n x) =ᵐ[phys] δword word (raw n)) ∧
                    Tendsto (rawOrd word) atTop (nhds (ordinary word))) ∧
                  (∀ k, k ≤ m → ∀ w : W k,
                    ((fun x : E => actual k w x) =ᵐ[phys.restrict Q] fun x => T k w x) ∧
                    (∀ n, (fun x : E => normNative k w n x) =ᵐ[phys] Dcov k (normalized n) w) ∧
                    Tendsto (normNative k w) atTop (nhds (actual k w))) ∧
                  ∀ (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
                    tsupport η ⊆ interior Q →
                    (∀ h : Gamma, ∀ x : E, η (h.val.1 x) = η x) →
                    let cutoff := fun n (x : E) => η x • normalized n x;
                    let Ind := Σ k : Fin (m+1), W k.val;
                    ∃ (Cη : ℝ) (limit : ∀ k : ℕ, W k → Lp A 2 phys)
                      (aη : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                      0 < Cη ∧
                      (∀ n, ContDiff ℝ ∞ (cutoff n) ∧ HasCompactSupport (cutoff n) ∧
                        tsupport (cutoff n) ⊆ tsupport η ∧ ∀ h : Gamma, act h (cutoff n) = cutoff n) ∧
                      TendstoUniformly cutoff (fun x => η x • u x) atTop ∧
                      ((fun x : E => limit 0 w₀ x) =ᵐ[phys] fun x => η x • T 0 w₀ x) ∧
                      (∀ k : ℕ, k < m → ∀ (i : Fin 4) (w : W k) (v : E → A), Test B v →
                        (∫ x : E, inner ℝ (limit (k+1) (Fin.cons i w) x) (v x) ∂phys) =
                          -(∫ x : E, inner ℝ (limit k w x) (δphys v i x) ∂phys) +
                            (∫ x : E, inner ℝ (correction k i w (fun a => limit k a x) x) (v x) ∂phys)) ∧
                      (∀ k, k ≤ m → ∀ w : W k,
                        (∀ᵐ x ∂phys, x ∉ tsupport η → limit k w x = 0) ∧
                        (∀ n, (fun x : E => aη k w n x) =ᵐ[phys] Dcov k (cutoff n) w) ∧
                        (∀ n, ∀ᵐ x ∂phys, x ∉ tsupport η → aη k w n x = 0) ∧
                        Tendsto (aη k w) atTop (nhds (limit k w)) ∧
                        ∀ n, eLpNorm (fun x : E => aη k w n x - limit k w x) 2 phys ≤
                          ENNReal.ofReal Cη *
                            ∑ j : Ind, eLpNorm (fun x : E =>
                              normNative j.1.val j.2 n x - actual j.1.val j.2 x) 2 (phys.restrict Q)) ∧
                      ∀ ε : ℝ, 0 < ε →
                        ∀ᶠ n in atTop, ∀ k, k ≤ m → ∀ w : W k, ‖aη k w n - limit k w‖ ≤ ε


private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension)
private abbrev W (k : ℕ) := Fin k → Fin 4
private abbrev Conn := Fin 4 → E → A →L[ℝ] A
private abbrev Tang := E → Fin 4 → Fin 4 → Fin 4 → ℝ
private abbrev Family := ∀ k, W k → E → A
private abbrev NativeLp (M : Measure E) := ∀ k, W k → Lp A 2 M
private abbrev DFamily := ∀ k, (E → A) → W k → E → A

open private Window Window.mk Window.openBall Window.openDomain Window.ballSubset
  Window.compactClosure Window.closureSubset Window.onBall Window.densitySmooth Window.densityPos
  weighted_finite pair pair_left pair_right pair_add_left derivative_smooth weighted_test local_supported_test operator_mem
  delta dir deltaWord TestOn weightedDelta covDerivative correction correctionFormula
  correction_eval correction_legal covStep covStep_legal
  Formula Formula.slot Formula.add Formula.apply Formula.sum Formula.eval Formula.deriv
  Legal Legal.slot Legal.add Legal.apply Legal.sum Legal.derive Legal.raise
  eval_mem eval_smooth eval_deriv eval_agrees value value_ae value_tendsto reverse reverse_legal
  reverse_smooth_value deltaWord_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndWeakJetsHaveOneActualCovariantAxisApproximation
open private localPhys local_weighted_smooth_ibp tendsto_pair same_covariant_recursion
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore

private abbrev scalarCoefficient (η : E → ℝ) (x : E) : A →L[ℝ] A :=
  η x • ContinuousLinearMap.id ℝ A

private theorem scalarCoefficient_support (η : E → ℝ) :
    tsupport (scalarCoefficient η) ⊆ tsupport η := by
  exact tsupport_smul_subset_left η (fun _ => ContinuousLinearMap.id ℝ A)

/-- A formula whose evaluation vanishes off the support of the scalar cutoff. -/
private inductive Supported (K : Set E) : Formula → Prop where
  | add {p q} : Supported K p → Supported K q → Supported K (Formula.add p q)
  | coefficient {a p} : tsupport a ⊆ K → Supported K (Formula.apply a p)
  | argument {a p} : Supported K p → Supported K (Formula.apply a p)
  | sum {s : ℕ} {p : Fin s → Formula} : (∀ j, Supported K (p j)) → Supported K (Formula.sum s p)

private theorem Supported.eval_eq_zero {K : Set E} {p : Formula} (hp : Supported K p)
    (T : Family) {x : E} (hx : x ∉ K) : Formula.eval p T x = 0 := by
  induction hp with
  | add _ _ ih ih' => simp only [Formula.eval, ih, ih', add_zero]
  | @coefficient a p ha =>
    simp only [Formula.eval, image_eq_zero_of_notMem_tsupport (fun h => hx (ha h)),
      zero_apply]
  | argument _ ih => simp only [Formula.eval, ih, map_zero]
  | sum _ ih => simp only [Formula.eval, ih, Finset.sum_const_zero]

private theorem Supported.derive {K : Set E} {p : Formula} (hp : Supported K p)
    (step : Fin 4 → (k : ℕ) → W k → Formula) (i : Fin 4) :
    Supported K (Formula.deriv step i p) := by
  induction hp with
  | add _ _ ih ih' => exact .add ih ih'
  | coefficient ha =>
    exact .add (.coefficient ha)
      (.coefficient ((tsupport_fderiv_apply_subset ℝ (dir i)).trans ha))
  | argument h ih => exact .add (.argument ih) (.argument h)
  | sum _ ih => exact .sum ih

private def replaceSlots (F : (k : ℕ) → W k → Formula) : Formula → Formula
  | Formula.slot k w => F k w
  | Formula.add p q => Formula.add (replaceSlots F p) (replaceSlots F q)
  | Formula.apply a p => Formula.apply a (replaceSlots F p)
  | Formula.sum s p => Formula.sum s (fun j => replaceSlots F (p j))

private theorem replaceSlots_legal {U : Set E} {k : ℕ} {p : Formula}
    (hp : Legal U k p) {F : (j : ℕ) → W j → Formula}
    (hF : ∀ j, j ≤ k → ∀ w, Legal U k (F j w)) :
    Legal U k (replaceSlots F p) := by
  induction hp with
  | slot j w hj => exact hF j hj w
  | add _ _ ih ih' => exact Legal.add ih ih'
  | apply ha _ ih => exact Legal.apply ha ih
  | sum _ ih => exact Legal.sum ih

private theorem replaceSlots_supported {K U : Set E} {k : ℕ} {p : Formula}
    (hp : Legal U k p) {F : (j : ℕ) → W j → Formula}
    (hF : ∀ j, j ≤ k → ∀ w, Supported K (F j w)) :
    Supported K (replaceSlots F p) := by
  induction hp with
  | slot j w hj => exact hF j hj w
  | add _ _ ih ih' => exact .add ih ih'
  | apply _ _ ih => exact .argument ih
  | sum _ ih => exact .sum ih

private theorem replaceSlots_eval {U : Set E} {k : ℕ} {p : Formula}
    (hp : Legal U k p) {F : (j : ℕ) → W j → Formula} {T S : Family} {x : E}
    (hF : ∀ j, j ≤ k → ∀ w, Formula.eval (F j w) T x = S j w x) :
    Formula.eval (replaceSlots F p) T x = Formula.eval p S x := by
  induction hp with
  | slot j w hj => exact hF j hj w
  | add _ _ ih ih' => simp only [replaceSlots, Formula.eval, ih, ih']
  | apply _ _ ih => simp only [replaceSlots, Formula.eval, ih]
  | sum _ ih => exact Finset.sum_congr rfl (fun j _ => ih j)

private def orderedCutoff (C : Conn) (Γ : Tang) (η : E → ℝ) : (k : ℕ) → W k → Formula
  | 0, w => Formula.apply (scalarCoefficient η) (Formula.slot 0 w)
  | k+1, w => Formula.deriv (covStep C Γ) (w 0) (orderedCutoff C Γ η k (Fin.tail w))

private theorem orderedCutoff_legal {U : Set E} {C : Conn} {Γ : Tang} {η : E → ℝ}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hη : ContDiff ℝ ∞ η) :
    ∀ k w, Legal U k (orderedCutoff C Γ η k w) := by
  intro k
  induction k with
  | zero => intro w; exact Legal.apply (hη.contDiffOn.smul contDiffOn_const) (Legal.slot 0 w le_rfl)
  | succ k ih =>
    intro w
    exact Legal.derive (ih (Fin.tail w)) hU (fun j hj a => covStep_legal hC hΓ (w 0) j hj a)

private theorem orderedCutoff_supported {C : Conn} {Γ : Tang} {η : E → ℝ} :
    ∀ k w, Supported (tsupport η) (orderedCutoff C Γ η k w) := by
  intro k
  induction k with
  | zero => intro w; exact .coefficient (scalarCoefficient_support η)
  | succ k ih => intro w; exact (ih (Fin.tail w)).derive (covStep C Γ) (w 0)

private theorem nativeSmoothOn {U : Set E} {C : Conn} {Γ : Tang}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {v : E → A} (hv : ContDiff ℝ ∞ v) (k : ℕ) (w : W k) :
    ContDiffOn ℝ ∞ (covDerivative C Γ k v w) U := by
  apply (eval_smooth (reverse_legal hU hC hΓ k w)
    (fun j _ a => (deltaWord_smooth v hv (List.ofFn a)).contDiffOn)).congr
  intro x hx
  exact (reverse_smooth_value hU hC hΓ v hv k w x hx).symm

private theorem orderedCutoff_eval {U : Set E} {C : Conn} {Γ : Tang}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) {v : E → A} (hv : ContDiff ℝ ∞ v) :
    ∀ k w x, x ∈ U →
      Formula.eval (orderedCutoff C Γ η k w) (fun j a => covDerivative C Γ j v a) x =
        deltaWord (List.ofFn w) (fun y => η y • v y) x := by
  let T : Family := fun j a => covDerivative C Γ j v a
  have hStep (i : Fin 4) (j : ℕ) (a : W j) (x : E) :
      delta i (T j a) x = Formula.eval (covStep C Γ i j a) T x := by
    have hNext : T (j+1) (Fin.cons i a) x = delta i (T j a) x +
        correction C Γ j i a (fun w => T j w x) x := by
      simp only [T, covDerivative, Fin.cons_zero, Fin.tail_cons]
    change _ = T (j+1) (Fin.cons i a) x + (-ContinuousLinearMap.id ℝ A)
      (Formula.eval (correctionFormula C Γ j i a (Formula.slot j)) T x)
    rw [correction_eval, hNext, neg_apply, id_apply]
    change delta i (T j a) x = (delta i (T j a) x +
      correction C Γ j i a (fun w => T j w x) x) +
        -(correction C Γ j i a (fun w => T j w x) x)
    abel
  intro k
  induction k with
  | zero =>
    intro w x hx
    simp [orderedCutoff, Formula.eval, scalarCoefficient, covDerivative]
  | succ k ih =>
    intro w x hx
    let p := orderedCutoff C Γ η k (Fin.tail w)
    have hDiff := eval_deriv (orderedCutoff_legal hU hC hΓ hη k (Fin.tail w)) hU
      (T := T) (fun j _ a => nativeSmoothOn hU hC hΓ hv j a)
      (step := covStep C Γ) (i := w 0) (fun j _ a y _ => hStep (w 0) j a y) hx
    have hEq : Formula.eval p T =ᶠ[𝓝 x] deltaWord (List.ofFn (Fin.tail w)) (fun y => η y • v y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (Fin.tail w) y hy
    change Formula.eval (Formula.deriv (covStep C Γ) (w 0) p) T x = _
    rw [← hDiff]
    have hD := congrArg (fun L : E →L[ℝ] A => L (dir (w 0))) (hEq.fderiv_eq (𝕜 := ℝ))
    rw [show delta (w 0) (Formula.eval p T) x =
      delta (w 0) (deltaWord (List.ofFn (Fin.tail w)) (fun y => η y • v y)) x from hD]
    rw [← Fin.cons_self_tail w, List.ofFn_cons]
    simp only [List.foldr_cons, Fin.cons_zero, Fin.tail_cons]

private def nativeCutoff (C : Conn) (Γ : Tang) (η : E → ℝ) (k : ℕ) (w : W k) : Formula :=
  replaceSlots (orderedCutoff C Γ η) (reverse C Γ k w)

private theorem nativeCutoff_legal {U : Set E} {C : Conn} {Γ : Tang} {η : E → ℝ}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hη : ContDiff ℝ ∞ η) (k : ℕ) (w : W k) :
    Legal U k (nativeCutoff C Γ η k w) :=
  replaceSlots_legal (reverse_legal hU hC hΓ k w)
    (fun j hj a => Legal.raise (orderedCutoff_legal hU hC hΓ hη j a) hj)

private theorem nativeCutoff_supported {U : Set E} {C : Conn} {Γ : Tang} {η : E → ℝ}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (k : ℕ) (w : W k) : Supported (tsupport η) (nativeCutoff C Γ η k w) :=
  replaceSlots_supported (reverse_legal hU hC hΓ k w)
    (fun j _ a => orderedCutoff_supported j a)

private theorem nativeCutoff_eval {U : Set E} {C : Conn} {Γ : Tang} {η : E → ℝ}
    (hU : IsOpen U) (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hη : ContDiff ℝ ∞ η) {v : E → A} (hv : ContDiff ℝ ∞ v)
    (k : ℕ) (w : W k) {x : E} (hx : x ∈ U) :
    Formula.eval (nativeCutoff C Γ η k w) (fun j a => covDerivative C Γ j v a) x =
      covDerivative C Γ k (fun y => η y • v y) w x := by
  exact (replaceSlots_eval (reverse_legal hU hC hΓ k w)
    (fun j _ a => orderedCutoff_eval hU hC hΓ hη hv j a x hx)).trans
      (reverse_smooth_value hU hC hΓ _ (hη.smul hv) k w x hx)




private abbrev BoundedSlot (m : ℕ) := Σ k : Fin (m+1), W k.val

private abbrev slotNorm (M : Measure E) (m : ℕ) (f : Family) : ℝ≥0∞ :=
  ∑ j : BoundedSlot m, eLpNorm (f j.1.val j.2) 2 M

private theorem eval_mem_of_slots {M : Measure E} {B U : Set E} {ρ : E → ℝ}
    (win : Window M B U ρ) {m : ℕ} {p : Formula} (hp : Legal U m p) {f : Family}
    (hf : ∀ k, k ≤ m → ∀ w, MemLp (f k w) 2 M) :
    MemLp (Formula.eval p f) 2 M := by
  induction hp with
  | slot k w hk => exact hf k hk w
  | add _ _ ih ih' => exact ih.add ih'
  | apply ha _ ih => exact operator_mem win ha.continuousOn ih
  | sum _ ih => exact memLp_finsetSum _ (fun j _ => ih j)

private theorem eval_sub (p : Formula) (f g : Family) (x : E) :
    Formula.eval p (fun k w y => f k w y - g k w y) x = Formula.eval p f x - Formula.eval p g x := by
  induction p with
  | slot k w => rfl
  | add p q ih ih' =>
    simp only [Formula.eval, ih, ih']
    abel
  | apply a p ih => simp only [Formula.eval, ih, map_sub]
  | sum n p ih => simp only [Formula.eval, ih, Finset.sum_sub_distrib]

private theorem eval_eLpNorm_bound {M : Measure E} {B U : Set E} {ρ : E → ℝ}
    (win : Window M B U ρ) {m : ℕ} {p : Formula} (hp : Legal U m p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ f : Family, (∀ k, k ≤ m → ∀ w, MemLp (f k w) 2 M) →
        eLpNorm (Formula.eval p f) 2 M ≤ ENNReal.ofReal c * slotNorm M m f := by
  classical
  have hTwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  induction hp with
  | slot k w hk =>
    refine ⟨1, zero_lt_one, fun f _ => ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact Finset.single_le_sum (f := fun j : BoundedSlot m => eLpNorm (f j.1.val j.2) 2 M)
      (fun _ _ => zero_le) (Finset.mem_univ ⟨⟨k, Nat.lt_succ_of_le hk⟩, w⟩)
  | @add p q hp hq ih ih' =>
    obtain ⟨a, ha, hA⟩ := ih
    obtain ⟨b, hb, hB⟩ := ih'
    refine ⟨a+b, add_pos ha hb, fun f hf => ?_⟩
    calc
      _ ≤ eLpNorm (Formula.eval p f) 2 M + eLpNorm (Formula.eval q f) 2 M := eLpNorm_add_le hTwo
      _ ≤ ENNReal.ofReal a * slotNorm M m f + ENNReal.ofReal b * slotNorm M m f :=
        add_le_add (hA f hf) (hB f hf)
      _ = _ := by rw [ENNReal.ofReal_add ha.le hb.le, add_mul]
  | @apply a p ha hp ih =>
    obtain ⟨c, hc, hcBound⟩ := ih
    obtain ⟨d, hd⟩ := (Window.compactClosure win).exists_bound_of_continuousOn
      (ha.continuousOn.mono (Window.closureSubset win))
    let R := max d 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨R*c, mul_pos hR hc, fun f hf => ?_⟩
    have hNorm : ∀ᵐ x ∂M, ‖a x (Formula.eval p f x)‖ ≤ R * ‖Formula.eval p f x‖ := by
      filter_upwards [(Window.onBall win)] with x hx
      exact ((a x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hd x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _))
    calc
      _ ≤ ENNReal.ofReal R * eLpNorm (Formula.eval p f) 2 M :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((operator_mem win ha.continuousOn (eval_mem_of_slots win hp hf)).aestronglyMeasurable)
          hNorm 2
      _ ≤ ENNReal.ofReal R * (ENNReal.ofReal c * slotNorm M m f) :=
        by gcongr; exact hcBound f hf
      _ = _ := by rw [ENNReal.ofReal_mul hR.le, mul_assoc]
  | @sum s p hp ih =>
    choose c hc hBound using ih
    refine ⟨1 + ∑ j, c j, add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun j _ => (hc j).le)), fun f hf => ?_⟩
    calc
      _ ≤ ∑ j : Fin s, eLpNorm (Formula.eval (p j) f) 2 M := by
        change eLpNorm (fun x => ∑ j, Formula.eval (p j) f x) 2 M ≤ _
        have hSum : (∑ j : Fin s, Formula.eval (p j) f) =
            (fun x => ∑ j, Formula.eval (p j) f x) := by
          funext x
          rw [Finset.sum_apply]
        rw [← hSum]
        exact eLpNorm_sum_le hTwo
      _ ≤ ∑ j, ENNReal.ofReal (c j) * slotNorm M m f :=
        Finset.sum_le_sum (fun j _ => hBound j f hf)
      _ = ENNReal.ofReal (∑ j, c j) * slotNorm M m f := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => (hc j).le)]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

private theorem restrictWindow {M : Measure E} {B U Q : Set E} {ρ : E → ℝ}
    (win : Window M B U ρ) : Window (M.restrict Q) B U ρ :=
  Window.mk (Window.openBall win) (Window.openDomain win) (Window.ballSubset win) (Window.compactClosure win) (Window.closureSubset win)
    (ae_restrict_of_ae (Window.onBall win)) (Window.densitySmooth win) (Window.densityPos win)

private theorem value_diff_bound {M : Measure E} {B U Q K : Set E} {ρ : E → ℝ}
    (win : Window M B U ρ) {m : ℕ} {p : Formula} (hp : Legal U m p)
    (hSupp : Supported K p) (hKQ : K ⊆ Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ F G : NativeLp M,
      eLpNorm (fun x => value win hp F x - value win hp G x) 2 M ≤
        ENNReal.ofReal c * slotNorm (M.restrict Q) m (fun k w x => F k w x - G k w x) := by
  obtain ⟨c, hc, hBound⟩ := eval_eLpNorm_bound (restrictWindow (Q := Q) win) hp
  refine ⟨c, hc, fun F G => ?_⟩
  let f : Family := fun k w x => F k w x - G k w x
  have hf (k : ℕ) (hk : k ≤ m) (w : W k) : MemLp (f k w) 2 M :=
    (Lp.memLp (F k w)).sub (Lp.memLp (G k w))
  have hSuppEval : Function.support (Formula.eval p f) ⊆ Q := by
    intro x hx
    by_contra hQ
    exact hx (hSupp.eval_eq_zero f (fun hxK => hQ (hKQ hxK)))
  have hEq : (fun x => value win hp F x - value win hp G x) =ᵐ[M] Formula.eval p f := by
    filter_upwards [value_ae win hp F, value_ae win hp G] with x hx hy
    rw [hx, hy]
    exact (eval_sub p (fun k w x => F k w x) (fun k w x => G k w x) x).symm
  rw [eLpNorm_congr_ae hEq, ← eLpNorm_restrict_eq_of_support_subset
    (eval_mem_of_slots win hp hf).aestronglyMeasurable hSuppEval]
  exact hBound f (fun k hk w => (hf k hk w).mono_measure Measure.restrict_le_self)

private theorem native_tsupport {C : Conn} {Γ : Tang} (v : E → A) :
    ∀ k w, tsupport (covDerivative C Γ k v w) ⊆ tsupport v := by
  have hZero : ∀ k w x, x ∉ tsupport v → covDerivative C Γ k v w x = 0 := by
    intro k
    induction k with
    | zero => intro w x hx; exact image_eq_zero_of_notMem_tsupport hx
    | succ k ih =>
      intro w x hx
      have hGerm : covDerivative C Γ k v (Fin.tail w) =ᶠ[𝓝 x] fun _ => (0 : A) := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
        exact ih (Fin.tail w) y hy
      have hDeriv : delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x = 0 := by
        have h := congrArg (fun L : E →L[ℝ] A => L (dir (w 0)))
          (hGerm.fderiv_eq (𝕜 := ℝ))
        simpa using h
      change delta (w 0) (covDerivative C Γ k v (Fin.tail w)) x +
        correction C Γ k (w 0) (Fin.tail w) (fun a => covDerivative C Γ k v a x) x = 0
      simp only [hDeriv, correction, ih _ _ hx, map_zero, smul_zero, Finset.sum_const_zero,
        sub_zero, add_zero]
  intro k w
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  by_contra hy
  exact hx (hZero k w x hy)

private theorem local_native_weak {B U : Set E} {ρ : E → ℝ}
    [IsFiniteMeasure (localPhys B ρ)]
    (win : Window (localPhys B ρ) B U ρ) {C : Conn} {Γ : Tang}
    (hC : ∀ i, ContDiffOn ℝ ∞ (C i) U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    {m : ℕ} {f : ℕ → E → A} (hf : ∀ n, TestOn B (f n))
    {F : NativeLp (localPhys B ρ)} {a : ℕ → NativeLp (localPhys B ρ)}
    (hAE : ∀ k, k ≤ m → ∀ w n, (fun x => a n k w x) =ᵐ[localPhys B ρ]
      covDerivative C Γ k (f n) w)
    (hT : ∀ k, k ≤ m → ∀ w, Tendsto (fun n => a n k w) atTop (𝓝 (F k w))) :
    ∀ k, k < m → ∀ (i : Fin 4) (w : W k) (v : E → A), TestOn B v →
      pair (localPhys B ρ) (F (k+1) (Fin.cons i w)) v =
        -pair (localPhys B ρ) (F k w) (weightedDelta ρ i v) +
          pair (localPhys B ρ) (fun x => correction C Γ k i w (fun j => F k j x) x) v := by
  intro k hk i w v hv
  let M := localPhys B ρ
  let p := correctionFormula C Γ k i w (Formula.slot k)
  have hp : Legal U k p := correction_legal hC hΓ k i w (fun j => Legal.slot k j le_rfl)
  let c := value win hp
  have hc (G : NativeLp M) : (fun x => c G x) =ᵐ[M]
      fun x => correction C Γ k i w (fun j => G k j x) x :=
    (value_ae win hp G).mono fun x hx =>
      hx.trans (correction_eval C Γ k i w (Formula.slot k) (fun l j x => G l j x) x)
  have hcA (n : ℕ) : (fun x => c (a n) x) =ᵐ[M] fun x =>
      correction C Γ k i w (fun j => covDerivative C Γ k (f n) j x) x := by
    exact (value_ae win hp (a n)).trans
      ((eval_agrees hp (fun l hl j => hAE l (hl.trans hk.le) j n)).mono fun x hx =>
        hx.trans (correction_eval C Γ k i w (Formula.slot k)
          (fun l j => covDerivative C Γ l (f n) j) x))
  have hcv : Tendsto (fun n => c (a n)) atTop (𝓝 (c F)) :=
    value_tendsto win hp (fun l hl j => hT l (hl.trans hk.le) j)
  have hV : MemLp v 2 M := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hdv := weighted_test win Subset.rfl hv i
  have hDV : MemLp (weightedDelta ρ i v) 2 M :=
    hdv.1.continuous.memLp_of_hasCompactSupport hdv.2.1
  have hLeft := tendsto_pair (hT (k+1) hk (Fin.cons i w)) hV
  have hRight := ((tendsto_pair (hT k hk.le w) hDV).neg).add (tendsto_pair hcv hV)
  have hEq (n : ℕ) :
      pair M (a n (k+1) (Fin.cons i w)) v =
        -pair M (a n k w) (weightedDelta ρ i v) + pair M (c (a n)) v := by
    rw [pair_left (hAE (k+1) hk (Fin.cons i w) n), pair_left (hAE k hk.le w n),
      pair_left (hcA n)]
    let g := covDerivative C Γ k (f n) w
    have hg : TestOn B g :=
      local_supported_test (Window.openDomain win) (Window.ballSubset win)
        (nativeSmoothOn (Window.openDomain win) hC hΓ (hf n).1 k w) (hf n) (native_tsupport (f n) k w)
    have hdg : TestOn B (delta i g) :=
      local_supported_test (Window.openDomain win) (Window.ballSubset win)
        (derivative_smooth (Window.openDomain win) hg.1.contDiffOn i) hg
        (tsupport_fderiv_apply_subset ℝ (dir i))
    have hCorrMem : MemLp (fun x =>
        correction C Γ k i w (fun j => covDerivative C Γ k (f n) j x) x) 2 M :=
      MemLp.ae_eq (hcA n) (Lp.memLp (c (a n)))
    have hNext : covDerivative C Γ (k+1) (f n) (Fin.cons i w) =
        fun x => delta i g x + correction C Γ k i w (fun j => covDerivative C Γ k (f n) j x) x := by
      funext x
      simp only [covDerivative, Fin.cons_zero, Fin.tail_cons, g]
    rw [hNext, pair_add_left (hdg.1.continuous.memLp_of_hasCompactSupport hdg.2.1) hCorrMem hV,
      local_weighted_smooth_ibp win Subset.rfl hg.1 hv i]
  rw [← pair_left (hc F)]
  exact tendsto_nhds_unique hLeft (hRight.congr (fun n => (hEq n).symm))




private theorem cutoff_uniform {Q : Set E} {η : E → ℝ} (hη : Continuous η)
    (hηCompact : HasCompactSupport η) (hηQ : tsupport η ⊆ Q)
    {f : ℕ → E → A} {u : E → A} (h : TendstoUniformlyOn f u atTop Q) :
    TendstoUniformly (fun n x => η x • f n x) (fun x => η x • u x) atTop := by
  obtain ⟨c, hc⟩ := hηCompact.exists_bound_of_continuousOn hη.continuousOn
  let C := max c 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / C) (div_pos hε hC)]
    with n hn x
  by_cases hx : x ∈ tsupport η
  · have hD := hn x (hηQ hx)
    have hNorm : ‖η x‖ ≤ C := (hc x hx).trans (le_max_left _ _)
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
    calc
      _ ≤ C * dist (u x) (f n x) := mul_le_mul_of_nonneg_right hNorm dist_nonneg
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hD hC
      _ = ε := by field_simp [hC.ne']
  · simp [image_eq_zero_of_notMem_tsupport hx, hε]

theorem the_same_original_normalized_end_jets_converge_after_their_actual_scalar_cutoff :
    expectedType := by
  classical
  unfold expectedType
  intro E A openBox vol d δ Test δword Gamma _ act mix avg radius hrad hBox B μ
    split axis Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap phys δphys Weak
    W w₀ U hU hClosed C Γ hC hΓ corr m T hInv hT hm hQBall
    V X op ofOp twoDet SU conj decode deck hDeckSU hDeck hSU
  obtain ⟨Dcov, hD0, hDnext, P, R, χ, hRSmooth, hRFormula, Kc, raw, normalized, u, n₀,
    hKc, hKcB, hRaw, hNormalized, hNorm, hu, hRawUniform, huDeck, huT, huSU, hNormSU,
    hNormUniform, ordinary, rawOrd, actual, normNative, hOrd, hNative⟩ :=
    OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore.the_original_end_weak_jets_have_one_strong_normalized_local_gauge_core
      Gamma radius hrad hBox split Q hQ hQB hQMap ρ hρ hρSmooth hρClosed hpos hρMap
      U hU hClosed C Γ hC hΓ m T hInv hT hm hQBall decode deck hDeckSU hDeck hSU
  refine ⟨Dcov, hD0, hDnext, P, R, χ, hRSmooth, hRFormula, Kc, raw, normalized, u, n₀,
    hKc, hKcB, hRaw, hNormalized, hNorm, hu, hRawUniform, huDeck, huT, huSU, hNormSU,
    hNormUniform, ordinary, rawOrd, actual, normNative, hOrd, hNative, ?_⟩
  intro η hη hηCompact hηInterior hηInv cutoff Ind
  let _ : IsFiniteMeasure phys := weighted_finite hρClosed
  have hηQ : tsupport η ⊆ Q := hηInterior.trans interior_subset
  have hηB : tsupport η ⊆ B := hηQ.trans hQB
  have hB : IsOpen B := Metric.isOpen_ball
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hClosed
  have hBC : closure B ⊆ Metric.closedBall (0 : E) radius :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hBallAE : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_restrict_mem hB.measurableSet)
  have win : Window phys B U ρ := Window.mk hB hU hBU
    ((isCompact_closedBall (0 : E) radius).of_isClosed_subset isClosed_closure hBC)
    (hBC.trans hClosed) hBallAE hρSmooth fun x hx => hpos x (Metric.ball_subset_closedBall hx)
  have hD (k : ℕ) (v : E → A) (w : W k) :
      Dcov k v w = covDerivative C Γ k v w :=
    same_covariant_recursion hD0 hDnext k v w
  have hCutSupport (n : ℕ) : tsupport (cutoff n) ⊆ tsupport η :=
    tsupport_smul_subset_left η (normalized n)
  have hCutSmooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := hη.smul (hNorm n).1
  have hCutCompact (n : ℕ) : HasCompactSupport (cutoff n) :=
    hηCompact.of_isClosed_subset (isClosed_tsupport _) (hCutSupport n)
  have hCutCov (n : ℕ) (h : Gamma) : act h (cutoff n) = cutoff n := by
    funext x
    have hInvAt : η (h.val.1.symm x) = η x := by
      simpa only [h.val.1.apply_symm_apply] using (hηInv h (h.val.1.symm x)).symm
    change h.val.2 (η (h.val.1.symm x) • normalized n (h.val.1.symm x)) =
      η x • normalized n x
    rw [hInvAt, map_smul]
    exact congrArg (fun a : A => η x • a) (congrFun ((hNorm n).2.2.2 h) x)
  have hCutUniform : TendstoUniformly cutoff (fun x => η x • u x) atTop :=
    cutoff_uniform hη.continuous hηCompact hηQ hNormUniform

  let p (k : ℕ) (w : W k) := nativeCutoff C Γ η k w
  have hp (k : ℕ) (w : W k) : Legal U k (p k w) := nativeCutoff_legal hU hC hΓ hη k w
  have hSupp (k : ℕ) (w : W k) : Supported (tsupport η) (p k w) :=
    nativeCutoff_supported hU hC hΓ k w
  let N (n : ℕ) : ∀ k, W k → Lp A 2 phys := fun k w => normNative k w n
  let F (k : ℕ) (w : W k) := value win (hp k w) actual
  let fn (k : ℕ) (w : W k) (n : ℕ) := value win (hp k w) (N n)
  have hEvalSupport (G : ∀ k, W k → Lp A 2 phys) (k : ℕ) (w : W k) :
      ∀ᵐ x ∂phys, x ∉ tsupport η → value win (hp k w) G x = 0 := by
    filter_upwards [value_ae win (hp k w) G] with x hx hxη
    exact hx.trans ((hSupp k w).eval_eq_zero (fun j a y => G j a y) hxη)
  have hRep (k : ℕ) (hk : k ≤ m) (w : W k) (n : ℕ) :
      (fun x => fn k w n x) =ᵐ[phys] covDerivative C Γ k (cutoff n) w := by
    have hJet (j : ℕ) (hj : j ≤ k) (a : W j) :
        (fun x => N n j a x) =ᵐ[phys] covDerivative C Γ j (normalized n) a := by
      rw [← hD j (normalized n) a]
      exact (hNative j (hj.trans hk) a).2.1 n
    filter_upwards [(value_ae win (hp k w) (N n)).trans (eval_agrees (hp k w) hJet),
      hBallAE] with x hx hxB
    exact hx.trans (nativeCutoff_eval hU hC hΓ hη (hNorm n).1 k w (hBU hxB))
  have hTendsto (k : ℕ) (hk : k ≤ m) (w : W k) :
      Tendsto (fn k w) atTop (𝓝 (F k w)) :=
    value_tendsto win (hp k w) (fun j hj a => (hNative j (hj.trans hk) a).2.2)
  have hZero : (fun x => F 0 w₀ x) =ᵐ[phys] fun x => η x • T 0 w₀ x := by
    have hAQ := (ae_restrict_iff' hQ.isClosed.measurableSet).1 ((hNative 0 (Nat.zero_le m) w₀).1)
    filter_upwards [value_ae win (hp 0 w₀) actual, hAQ] with x hx hAt
    change F 0 w₀ x = η x • actual 0 w₀ x at hx
    rw [hx]
    by_cases hxQ : x ∈ Q
    · rw [hAt hxQ]
    · rw [image_eq_zero_of_notMem_tsupport (fun hxη => hxQ (hηQ hxη)), zero_smul, zero_smul]
  have hEach (j : Ind) :
      ∃ c : ℝ, 0 < c ∧ ∀ n,
        eLpNorm (fun x => fn j.1.val j.2 n x - F j.1.val j.2 x) 2 phys ≤
          ENNReal.ofReal c * slotNorm (phys.restrict Q) m
            (fun k w x => normNative k w n x - actual k w x) := by
    have hj : j.1.val ≤ m := Nat.le_of_lt_succ j.1.isLt
    obtain ⟨c, hc, hBound⟩ :=
      value_diff_bound win (Legal.raise (hp j.1.val j.2) hj) (hSupp j.1.val j.2) hηQ
    exact ⟨c, hc, fun n => hBound (N n) actual⟩
  choose c hc hBound using hEach
  let Cη : ℝ := 1 + ∑ j : Ind, c j
  have hCη : 0 < Cη := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => (hc j).le))
  have hcη (j : Ind) : c j ≤ Cη :=
    (Finset.single_le_sum (fun l _ => (hc l).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hTail (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ k, k ≤ m → ∀ w : W k, ‖fn k w n - F k w‖ ≤ ε := by
    have hEvent (j : Ind) :
        ∀ᶠ n in atTop, ‖fn j.1.val j.2 n - F j.1.val j.2‖ ≤ ε := by
      filter_upwards [Metric.tendsto_nhds.mp
        (hTendsto j.1.val (Nat.le_of_lt_succ j.1.isLt) j.2) ε hε] with n hn
      exact (by simpa only [dist_eq_norm] using hn : ‖fn j.1.val j.2 n - F j.1.val j.2‖ < ε).le
    filter_upwards [eventually_all.mpr hEvent] with n hn k hk w
    exact hn ⟨⟨k, Nat.lt_succ_of_le hk⟩, w⟩
  refine ⟨Cη, F, fn, hCη, (fun n => ⟨hCutSmooth n, hCutCompact n, hCutSupport n, hCutCov n⟩),
    hCutUniform, hZero, ?_, ?_, hTail⟩
  · exact local_native_weak win hC hΓ
      (fun n => ⟨hCutSmooth n, hCutCompact n, (hCutSupport n).trans hηB⟩) hRep hTendsto
  · intro k hk w
    refine ⟨hEvalSupport actual k w, ?_, (fun n => hEvalSupport (N n) k w),
      hTendsto k hk w, ?_⟩
    · intro n
      rw [hD k (cutoff n) w]
      exact hRep k hk w n
    · intro n
      let j : Ind := ⟨⟨k, Nat.lt_succ_of_le hk⟩, w⟩
      refine (hBound j n).trans ?_
      gcongr
      exact hcη j



end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedEndJetsHaveTheirSameWeightedCutoffErrors
