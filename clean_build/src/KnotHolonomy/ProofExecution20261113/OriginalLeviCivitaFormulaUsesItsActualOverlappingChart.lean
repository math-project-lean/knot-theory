import KnotHolonomy.ProofExecution20261113.OriginalChristoffelFormulaUsesItsActualExtendedChartTransitions

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalLeviCivitaFormulaUsesItsActualOverlappingChart

universe u

def ExpectedWholeB2346 : Prop :=
  ∀ (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothMetric (n := d) M)
    (Y X : CovariantSobolev.VectorField (n := d) (M := M))
    (a q : M),
    ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞
      (fun z => (⟨z,Y z⟩ : TangentBundle (𝓡 d) M)) q →
    let ea := extChartAt (𝓡 d) a
    let eq := extChartAt (𝓡 d) q
    q ∈ ea.source →
    let x := ea q
    let y := eq q
    let F := eq ∘ ea.symm
    let va := CovariantSobolev.chartVector a
    let vq := CovariantSobolev.chartVector q
    let DX := fderiv ℝ F x
    let A := fun (c : M) (z : Model d) (v w : Model d) => WithLp.toLp 2
      (fun out : Fin d => ∑ i : Fin d, ∑ j : Fin d,
        CovariantSobolev.christoffel g c z out i j * v i * w j)
    let cXa := va X x
    let cYa := va Y x
    let cXq := vq X y
    let cYq := vq Y y
    cXq = DX cXa ∧ cYq = DX cYa ∧
    (fderiv ℝ (vq Y) y cXq + A q y cXq cYq =
      DX (fderiv ℝ (va Y) x cXa + A a x cXa cYa)) ∧
    (CovariantSobolev.leviCivitaFormula g Y X q =
      ∑ i : Fin d, (fderiv ℝ (va Y) x cXa + A a x cXa cYa) i • chartFrame a x i)

set_option backward.isDefEq.respectTransparency false

open CovariantSobolev

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓡 d) ∞ M]

local notation "Iₘ" => 𝓡 d
local notation "I₀" => 𝓘(ℝ, Model d)
local notation "basis" => EuclideanSpace.basisFun (Fin d) ℝ
local notation "chart" a => extChartAt Iₘ a
local notation "coord" r => PiLp.proj 2 (fun _ : Fin d => ℝ) (𝕜 := ℝ) r

private def chartOverlap (a b : M) : Set (Model d) :=
  (chart a).target ∩ (chart a).symm ⁻¹' (chart b).source

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartOverlap_open (a b : M) : IsOpen (chartOverlap (d := d) a b) :=
  (continuousOn_extChartAt_symm (I := Iₘ) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := Iₘ) a) (isOpen_extChartAt_source (I := Iₘ) b)

private theorem chartInverse_smooth (a : M) {z : Model d}
    (hz : z ∈ (chart a).target) :
    ContMDiffAt I₀ Iₘ ∞ (chart a).symm z :=
  (contMDiffWithinAt_extChartAt_symm_target a hz).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)

private theorem chartTransition_smooth (a b : M) {z : Model d}
    (hz : z ∈ chartOverlap a b) :
    ContDiffAt ℝ ∞ ((chart b) ∘ (chart a).symm) z := by
  have hb : (chart a).symm z ∈ (chartAt (Model d) b).source := by
    rw [← extChartAt_source Iₘ b]
    exact hz.2
  exact ((contMDiffAt_extChartAt' (I := Iₘ) (x := b) hb).comp z
    (chartInverse_smooth a hz.1)).contDiffAt

private theorem chartTransition_derivative (a b : M) {z : Model d}
    (hz : z ∈ chartOverlap a b) :
    fderiv ℝ ((chart b) ∘ (chart a).symm) z =
      (mfderiv Iₘ I₀ (chart b) ((chart a).symm z)) ∘L
        (mfderiv I₀ Iₘ (chart a).symm z) := by
  have hb : (chart a).symm z ∈ (chartAt (Model d) b).source := by
    rw [← extChartAt_source Iₘ b]
    exact hz.2
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := Iₘ) hb)
    ((chartInverse_smooth a hz.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact h

private theorem chartVector_transition (a b : M) (Y : VectorField (n := d) (M := M))
    {z : Model d} (hz : z ∈ chartOverlap a b) :
    chartVector b Y (((chart b) ∘ (chart a).symm) z) =
      fderiv ℝ ((chart b) ∘ (chart a).symm) z (chartVector a Y z) := by
  let p := (chart a).symm z
  have hb : (chart b).symm (((chart b) ∘ (chart a).symm) z) = p :=
    (chart b).left_inv hz.2
  have ha := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := Iₘ) hz.1
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at ha
  have hY := congrArg (fun L : TangentSpace Iₘ p →L[ℝ] TangentSpace Iₘ p => L (Y p)) ha
  dsimp only [chartVector]
  rw [hb, chartTransition_derivative a b hz]
  change (mfderiv Iₘ I₀ (chart b) p) (Y p) =
    (mfderiv Iₘ I₀ (chart b) p)
      ((mfderiv I₀ Iₘ (chart a).symm z) ((mfderiv Iₘ I₀ (chart a) p) (Y p)))
  exact congrArg (fun v => mfderiv Iₘ I₀ (chart b) p v) hY.symm

private theorem chartVector_differentiableAt_overlap
    (a : M) (Y : VectorField (n := d) (M := M)) {z : Model d}
    (hz : z ∈ (chart a).target)
    (hY : ContMDiffAt Iₘ (Iₘ).tangent ∞
      (fun p => (⟨p,Y p⟩ : TangentBundle Iₘ M)) ((chart a).symm z)) :
    DifferentiableAt ℝ (chartVector a Y) z := by
  let e := trivializationAt (Model d) (TangentSpace Iₘ (M := M)) a
  have hmem {w : Model d} (hw : w ∈ (chart a).target) : (chart a).symm w ∈ e.baseSet := by
    dsimp only [e]
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source Iₘ a]
    exact (chart a).map_target hw
  have hlocal := (e.contMDiffAt_section_iff (hmem hz)).mp hY
  have hc := (hlocal.comp z (chartInverse_smooth a hz)).contDiffAt
  apply (hc.differentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with w hw
  let p := (chart a).symm w
  have hpb : p ∈ e.baseSet := hmem hw
  have hps : p ∈ (chartAt (Model d) a).source := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hpb
  have hD : e.continuousLinearMapAt ℝ p = mfderiv Iₘ I₀ (chart a) p :=
    TangentBundle.continuousLinearMapAt_trivializationAt (I := Iₘ) hps
  change chartVector a Y w = (e ⟨p, Y p⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hpb, hD]
  rfl

private theorem sum_basis (v : Model d) : (∑ i : Fin d, v i • basis i) = v := by
  simpa only [EuclideanSpace.basisFun_repr] using (basis).sum_repr v

private theorem scalar_expand (L : Model d →L[ℝ] ℝ) (v : Model d) :
    L v = ∑ i : Fin d, v i * L (basis i) := by
  calc
    L v = L (∑ i : Fin d, v i • basis i) := congrArg L (sum_basis v).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private theorem linear_component (L : Model d →L[ℝ] Model d) (v : Model d) (r : Fin d) :
    L v r = ∑ i : Fin d, v i * L (basis i) r :=
  scalar_expand ((coord r).comp L) v

omit [IsManifold (𝓡 d) ∞ M] in
private theorem frameSum_eq_inverse (a : M) (z : Model d) (v : Model d) :
    (∑ i : Fin d, v i • chartFrame a z i) = mfderiv I₀ Iₘ (chart a).symm z v := by
  let L := mfderiv I₀ Iₘ (chart a).symm z
  change (∑ i : Fin d, v i • L (basis i)) = L v
  simp_rw [← L.map_smul]
  rw [← map_sum L, sum_basis]

private theorem frameSum_transition (a b : M) {z : Model d}
    (hz : z ∈ chartOverlap a b) (v : Model d) :
    (∑ i : Fin d, v i • chartFrame a z i) =
      ∑ i : Fin d, (fderiv ℝ ((chart b) ∘ (chart a).symm) z v) i •
        chartFrame b (((chart b) ∘ (chart a).symm) z) i := by
  let p := (chart a).symm z
  have hb := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := Iₘ) (x := b) (y := p) hz.2
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hb
  rw [frameSum_eq_inverse, frameSum_eq_inverse, chartTransition_derivative a b hz]
  exact (congrArg (fun L : TangentSpace Iₘ p →L[ℝ] TangentSpace Iₘ p =>
    L (mfderiv I₀ Iₘ (chart a).symm z v)) hb).symm

private theorem hessian_component {F : Model d → Model d} {x : Model d}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) x) (v w : Model d) (r : Fin d) :
    (fderiv ℝ (fderiv ℝ F) x v) w r =
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun z => fderiv ℝ F z (basis j) r) x (basis i) * v i * w j := by
  let K := fderiv ℝ (fderiv ℝ F) x
  let read (t : Model d) : (Model d →L[ℝ] Model d) →L[ℝ] ℝ :=
    (coord r).comp (ContinuousLinearMap.apply ℝ (Model d) t)
  change ((read w).comp K) v = _
  rw [scalar_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * (K (basis i)) w r = _
  rw [linear_component (K (basis i)) w r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : HasFDerivAt (fun z => fderiv ℝ F z (basis j) r)
      ((read (basis j)).comp K) x :=
    (read (basis j)).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hh.fderiv]
  change v i * (w j * (K (basis i)) (basis j) r) =
    (K (basis i)) (basis j) r * v i * w j
  ring

private def christoffelProduct (g : SmoothMetric (n := d) M) (a : M)
    (x v w : Model d) : Model d :=
  WithLp.toLp 2 (fun r : Fin d =>
    ∑ i : Fin d, ∑ j : Fin d, christoffel g a x r i j * v i * w j)

private theorem contract_linear (B : Fin d → Fin d → ℝ)
    (L : Model d →L[ℝ] Model d) (v w : Model d) :
    (∑ p : Fin d, ∑ q : Fin d, B p q * (L v) p * (L w) q) =
      ∑ i : Fin d, ∑ j : Fin d,
        (∑ p : Fin d, ∑ q : Fin d, B p q * L (basis i) p * L (basis j) q) * v i * w j := by
  let t (p q i j : Fin d) := B p q * L (basis i) p * L (basis j) q * v i * w j
  calc
    _ = ∑ p : Fin d, ∑ q : Fin d, ∑ j : Fin d, ∑ i : Fin d, t p q i j := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [linear_component L v p, linear_component L w q]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      dsimp only [t]
      ring
    _ = ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin d, ∑ j : Fin d, t p q i j :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ p : Fin d, ∑ i : Fin d, ∑ q : Fin d, ∑ j : Fin d, t p q i j :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ j : Fin d, t p q i j := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ p : Fin d, ∑ j : Fin d, ∑ q : Fin d, t p q i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ p : Fin d, ∑ q : Fin d, t p q i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [t, Finset.sum_mul]

omit [IsManifold (𝓡 d) ∞ M] in
private theorem christoffelProduct_transition
    (g : SmoothMetric (n := d) M) (a b : M) (x y : Model d)
    (F : Model d → Model d) (v w : Model d)
    (hF : DifferentiableAt ℝ (fderiv ℝ F) x)
    (hΓ : ∀ r i j : Fin d,
      (∑ k : Fin d, fderiv ℝ F x (basis k) r * christoffel g a x k i j) =
        fderiv ℝ (fun z => fderiv ℝ F z (basis j) r) x (basis i) +
          ∑ p : Fin d, ∑ q : Fin d, christoffel g b y r p q *
            fderiv ℝ F x (basis i) p * fderiv ℝ F x (basis j) q) :
    fderiv ℝ F x (christoffelProduct g a x v w) =
      (fderiv ℝ (fderiv ℝ F) x v) w +
        christoffelProduct g b y (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  let L := fderiv ℝ F x
  let H (r i j : Fin d) := fderiv ℝ (fun z => fderiv ℝ F z (basis j) r) x (basis i)
  let B (r i j : Fin d) :=
    ∑ p : Fin d, ∑ q : Fin d, christoffel g b y r p q * L (basis i) p * L (basis j) q
  ext r
  rw [PiLp.add_apply, hessian_component hF, linear_component L]
  change (∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, christoffel g a x k i j * v i * w j) *
    L (basis k) r) = (∑ i : Fin d, ∑ j : Fin d, H r i j * v i * w j) +
      ∑ p : Fin d, ∑ q : Fin d, christoffel g b y r p q * (L v) p * (L w) q
  rw [contract_linear (christoffel g b y r) L v w]
  let t (k i j : Fin d) := L (basis k) r * christoffel g a x k i j * v i * w j
  calc
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, t k i j := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [t]
      ring
    _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, t k i j := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, t k i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, (H r i j + B r i j) * v i * w j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [t, ← Finset.sum_mul]
      rw [hΓ r i j]
    _ = _ := by
      simp only [B, add_mul, Finset.sum_add_distrib]

private theorem chartVector_derivative_transition
    (a b : M) (Y : VectorField (n := d) (M := M))
    {x : Model d} (hx : x ∈ chartOverlap a b)
    (ha : DifferentiableAt ℝ (chartVector a Y) x)
    (hb : DifferentiableAt ℝ (chartVector b Y) (((chart b) ∘ (chart a).symm) x))
    (v : Model d) :
    let F := (chart b) ∘ (chart a).symm
    fderiv ℝ (chartVector b Y) (F x) (fderiv ℝ F x v) =
      fderiv ℝ F x (fderiv ℝ (chartVector a Y) x v) +
        (fderiv ℝ (fderiv ℝ F) x v) (chartVector a Y x) := by
  let F := (chart b) ∘ (chart a).symm
  have hF := chartTransition_smooth a b hx
  have hDF := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hleft := hb.hasFDerivAt.comp x (hF.differentiableAt (by simp)).hasFDerivAt
  have heq : ((chartVector b Y) ∘ F) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ F z (chartVector a Y z)) := by
    filter_upwards [(chartOverlap_open a b).mem_nhds hx] with z hz
    exact chartVector_transition a b Y hz
  have hright := hDF.hasFDerivAt.clm_apply ha.hasFDerivAt
  have he := hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv)
  exact congrArg (fun L : Model d →L[ℝ] Model d => L v) he

theorem the_original_levi_civita_formula_uses_its_actual_overlapping_chart :
    ExpectedWholeB2346.{u} := by
  intro d M _ _ _ g Y X a q hY
  dsimp only
  intro hq
  let ea := extChartAt (𝓡 d) a
  let eq := extChartAt (𝓡 d) q
  let x := ea q
  let y := eq q
  let F := eq ∘ ea.symm
  let L := fderiv ℝ F x
  let v := chartVector a X x
  let w := chartVector a Y x
  let vq := chartVector q X y
  let wq := chartVector q Y y
  let C := fderiv ℝ (chartVector a Y) x v + christoffelProduct g a x v w
  let Cq := fderiv ℝ (chartVector q Y) y vq + christoffelProduct g q y vq wq
  change vq = L v ∧ wq = L w ∧ Cq = L C ∧
    leviCivitaFormula g Y X q = ∑ i : Fin d, C i • chartFrame a x i
  have hqq : q ∈ eq.source := mem_extChartAt_source q
  have hxa : x ∈ ea.target := ea.map_source hq
  have hyq : y ∈ eq.target := eq.map_source hqq
  have hal : ea.symm x = q := ea.left_inv hq
  have hql : eq.symm y = q := eq.left_inv hqq
  have hx : x ∈ chartOverlap a q := ⟨hxa, by
    change ea.symm x ∈ eq.source
    rwa [hal]⟩
  have hy : F x = y := congrArg eq hal
  have hV : vq = L v := by
    simpa only [hy] using (show chartVector q X (F x) = L v from chartVector_transition a q X hx)
  have hW : wq = L w := by
    simpa only [hy] using (show chartVector q Y (F x) = L w from chartVector_transition a q Y hx)
  have hda := chartVector_differentiableAt_overlap a Y hxa (by
    change ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞ _ (ea.symm x)
    rwa [hal])
  have hdq := chartVector_differentiableAt_overlap q Y hyq (by
    change ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞ _ (eq.symm y)
    rwa [hql])
  have hdq' : DifferentiableAt ℝ (chartVector q Y) (F x) := by rwa [hy]
  have hdy := chartVector_derivative_transition a q Y hx hda hdq' v
  change fderiv ℝ (chartVector q Y) (F x) (L v) =
    L (fderiv ℝ (chartVector a Y) x v) + (fderiv ℝ (fderiv ℝ F) x v) w at hdy
  rw [hy, ← hV] at hdy
  have hF : ContDiffAt ℝ ∞ F x := chartTransition_smooth a q hx
  have hDF := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hΓ :=
    (@OriginalChristoffelFormulaUsesItsActualExtendedChartTransitions.the_original_christoffel_formula_uses_its_actual_extended_chart_transitions
      d M _ _ _ g a q q hq hqq).2.2
  have hCΓ := christoffelProduct_transition g a q x y F v w hDF hΓ
  have hC : Cq = L C := by
    dsimp only [C, Cq]
    rw [hdy, hV, hW, map_add, hCΓ]
    exact add_assoc _ _ _
  refine ⟨hV, hW, hC, ?_⟩
  have hframes := frameSum_transition a q hx C
  change (∑ i : Fin d, C i • chartFrame a x i) =
    ∑ i : Fin d, (L C) i • chartFrame q (F x) i at hframes
  rw [hy, ← hC] at hframes
  exact hframes.symm

end KnotHolonomy.ProofExecution20261113.OriginalLeviCivitaFormulaUsesItsActualOverlappingChart
