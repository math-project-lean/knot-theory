import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasCoherentIntegralOrientation
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereSignedIntegralLocalizesAtItsActualFiber
import KnotHolonomy.ProofExecution20261113.OriginalIntegralSingularMapIsTheSumOfItsFiniteLocalMaps
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereLocalIntegralMapHasItsJacobianSign

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113 Manifold CategoryTheory DifferentialGeometry.Topology
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval Matrix Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B830:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_73cb5327e8bd_B830_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B830" then
    IO.FS.withFile "B830_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := S4StereographicMetric.E4
private abbrev S3 := ↥(Metric.sphere (0 : E4) 1)

private def pointRead (chart : Bool → OpenPartialHomeomorph E3 S3)
    (c : Bool) (p : S3) (hp : p ∈ (chart c).target) :
    integralLocalHomology 3 p →ₗ[ℤ] integralLocalHomology 3 (0 : E3) :=
  let x := (chart c).symm p
  let f : ContinuousMap E3 E3 := ⟨fun z => z - x, continuous_id.sub continuous_const⟩
  let h : MapsTo f ({x}ᶜ : Set E3) ({(0 : E3)}ᶜ : Set E3) :=
    fun _ hz => sub_ne_zero.mpr hz
  (integralRelativeHomologyMap 3 f h).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 3 (chart c).symm p hp).hom.hom

private theorem pointRead_transport (chart : Bool → OpenPartialHomeomorph E3 S3)
    (c : Bool) (p q : S3) (h : p = q)
    (hp : p ∈ (chart c).target) (hq : q ∈ (chart c).target)
    (Z : Type) [AddCommGroup Z] [Module ℤ Z]
    (L : Z →ₗ[ℤ] integralLocalHomology 3 p) :
    (pointRead chart c q hq).comp
        (Eq.mp (congrArg (fun y : S3 => Z →ₗ[ℤ] integralLocalHomology 3 y) h) L) =
      (pointRead chart c p hp).comp L := by
  cases h
  rfl

private theorem determinant_sign_integer (a : ℝ) (ha : a ≠ 0) :
    (SignType.sign a : ℤ) = if 0 < a then 1 else -1 := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · simp [sign_neg hn, hn.not_gt]
  · simp [sign_pos hp, hp]

private theorem unique_integral_scalar {H : Type} [AddCommGroup H] [Module ℤ H]
    (q : H ≃ₗ[ℤ] ℤ) {L : H →ₗ[ℤ] H} (d m : ℤ)
    (h : L = m • (LinearMap.id : H →ₗ[ℤ] H)) :
    L = d • (LinearMap.id : H →ₗ[ℤ] H) ↔ d = m := by
  constructor
  · intro hd
    have hv := congrArg q (LinearMap.congr_fun (hd.symm.trans h) (q.symm 1))
    change q (d • q.symm (1 : ℤ)) = q (m • q.symm (1 : ℤ)) at hv
    have hq (n : ℤ) : q (n • q.symm (1 : ℤ)) = n := by
      calc
        _ = n • q (q.symm (1 : ℤ)) := q.toAddEquiv.toAddMonoidHom.map_zsmul n _
        _ = n := by
          rw [q.apply_symm_apply, zsmul_eq_mul, mul_one]
          exact Int.cast_id
    exact (hq d).symm.trans (hv.trans (hq m))
  · rintro rfl
    exact h

run_cmd recordBoundary "POINT_READ_AND_INTEGER_SCALAR_HELPERS"



theorem the_original_quaternion_sphere_jacobian_gives_its_canonical_integral_degree :
let E4 := S4StereographicMetric.E4;
let eq := Metric.sphere (0 : E4) 1;
let S := ↥eq;
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
∀ (O : Set E4) (F : E4 → E4) (f : S → S) (U : Set S),
  IsOpen O → eq ⊆ O → MapsTo F O eq →
  ContDiffOn ℝ ∞ F O → (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) →
  (∀ u : S, F u = (f u : E4)) → IsOpen U → U.Nonempty →
  let D := fun x : E4 =>
    Matrix.det (Matrix.of fun (i j : Fin 4) =>
      (fderiv ℝ F x (b j)) i + F x i * x j);
  ∃ (y : S) (W : Set S), y ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
    let V := f ⁻¹' ({y} : Set S);
    ∃ hV : V.Finite,
      letI : Fintype V := hV.fintype;
      ∃ e : V → OpenPartialHomeomorph S S,
        (∀ x : V, (x : S) ∈ (e x).source ∧ (e x).target = W ∧
          (e x) x = y ∧ EqOn (e x) f (e x).source ∧
          ∀ u ∈ (e x).source, D u ≠ 0) ∧
        Pairwise (fun x z : V => Disjoint (e x).source (e z).source) ∧
        f ⁻¹' W = ⋃ x : V, (e x).source ∧
        let ε := fun x : V => if 0 < D (x : S) then (1 : ℤ) else -1;
        (∀ x : V, ∀ u ∈ (e x).source, D u = (ε x : ℝ) * |D u|) ∧
        let H := integralSingularHomology 3 S;
        let fCont : ContinuousMap S S := ⟨f, hf.continuous⟩;
        (∀ d : ℤ, integralSingularHomologyMap 3 fCont = d • (LinearMap.id : H →ₗ[ℤ] H) ↔
          d = ∑ x : V, ε x) ∧
        (∀ a : S → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a →
          Integrable a σ ∧ Integrable (fun u : S => D u * a (f u)) σ ∧
          (∫ u : S, D u * a (f u) ∂σ) = ((∑ x : V, ε x : ℤ) : ℝ) *
            (∫ u : S, a u ∂σ)) := by
  intro E4₀ eq S σ b O F f U hO hEq hSphere hF hf hRead hU hNonempty D
  obtain ⟨y, W, hy, hW, hWU, hV, e, hSheets, hDisjoint, hUnion, hSign, hIntegral⟩ :=
    OriginalQuaternionSphereSignedIntegralLocalizesAtItsActualFiber.the_original_quaternion_sphere_signed_integral_localizes_at_its_actual_fiber
      O F f U hO hEq hSphere hF hf hRead hU hNonempty
  let V := f ⁻¹' ({y} : Set S)
  let _ : Fintype V := hV.fintype
  let H := integralSingularHomology 3 S
  let fCont : ContinuousMap S S := ⟨f, hf.continuous⟩
  let ε := fun x : V => if 0 < D (x : S) then (1 : ℤ) else -1
  refine ⟨y, W, hy, hW, hWU, hV, e, hSheets, hDisjoint, hUnion, hSign, ?_, hIntegral⟩
  obtain ⟨chart, hChart, q, r, hNormalized⟩ :=
    OriginalQuaternionSphereHasCoherentIntegralOrientation.the_original_quaternion_sphere_has_coherent_integral_orientation
  have hCover (x : S) : ∃ c : Bool, x ∈ (chart c).target := by
    have hTrue := (hChart true).2.1
    have hFalse := (hChart false).2.1
    by_cases hx : (x : E4) 0 = 1
    · refine ⟨false, ?_⟩
      rw [hFalse]
      change (x : E4) 0 ≠ -1
      rw [hx]
      norm_num
    · exact ⟨true, hTrue.symm ▸ hx⟩
  obtain ⟨cy, hcy⟩ := hCover y
  choose c hc using fun x : V => hCover (x : S)
  let k := Fintype.card V
  let enum : Fin k ≃ V := (Fintype.equivFin V).symm
  let p : Fin k → S := fun i => (enum i : S)
  let sheet : Fin k → OpenPartialHomeomorph S S := fun i => e (enum i)
  have hpInj : Function.Injective p :=
    Subtype.val_injective.comp enum.injective
  have hFiber (x : S) : fCont x = y ↔ x ∈ Set.range p := by
    constructor
    · intro hx
      let z : V := ⟨x, mem_singleton_iff.mpr hx⟩
      exact ⟨enum.symm z, congrArg Subtype.val (enum.apply_symm_apply z)⟩
    · rintro ⟨i, rfl⟩
      exact mem_singleton_iff.mp (enum i).property
  have hSrc (i : Fin k) : p i ∈ (sheet i).source := (hSheets (enum i)).1
  have hVal (i : Fin k) : sheet i (p i) = y := (hSheets (enum i)).2.2.1
  have hEqOn (i : Fin k) : EqOn (sheet i) fCont (sheet i).source :=
    (hSheets (enum i)).2.2.2.1
  have hDis (i j : Fin k) (hij : i ≠ j) : Disjoint (sheet i).source (sheet j).source :=
    hDisjoint (fun he => hij (enum.injective he))
  obtain ⟨_, _, hAbs⟩ :=
    OriginalIntegralSingularMapIsTheSumOfItsFiniteLocalMaps.the_original_integral_singular_map_is_the_sum_of_its_finite_local_maps
      S S 3 k p y fCont sheet hpInj hFiber hSrc hVal hEqOn hDis
  let loc₀ (i : Fin k) :=
    (integralLocalHomologyOpenPartialHomeomorphIso 3 (sheet i) (p i) (hSrc i)).hom.hom
  let loc (i : Fin k) :=
    Eq.mp (congrArg
      (fun z : S => integralLocalHomology 3 (p i) →ₗ[ℤ] integralLocalHomology 3 z) (hVal i))
      (loc₀ i)
  let readY := pointRead chart cy y hcy
  let absTo (x : S) := integralAbsoluteToRelative 3 ({x}ᶜ : Set S)
  let normalize : H →ₗ[ℤ] integralLocalHomology 3 (0 : E3) :=
    r.symm.toLinearMap.comp q.toLinearMap
  have hNormalize (a : Bool) (x : S) (hx : x ∈ (chart a).target) :
      (pointRead chart a x hx).comp (absTo x) = normalize := hNormalized a x hx
  have hSameSign (i : Fin k) (v : H) :
      readY (loc i (absTo (p i) v)) = ε (enum i) • normalize v := by
    have hz : D (p i) ≠ 0 := (hSheets (enum i)).2.2.2.2 (p i) (hSrc i)
    have hyi : sheet i (p i) ∈ (chart cy).target := (hVal i).symm ▸ hcy
    have hs :=
      (OriginalQuaternionSphereLocalIntegralMapHasItsJacobianSign.the_original_quaternion_sphere_local_integral_map_has_its_jacobian_sign
        chart hChart O F f (sheet i) hO hEq hSphere hF hf hRead (hEqOn i)
        (c (enum i)) cy (p i) (hSrc i) (hc (enum i)) hyi hz).2
    change (pointRead chart cy (sheet i (p i)) hyi).comp (loc₀ i) =
      (SignType.sign (D (p i)) : ℤ) • pointRead chart (c (enum i)) (p i) (hc (enum i)) at hs
    rw [determinant_sign_integer _ hz] at hs
    have hTransport := pointRead_transport chart cy (sheet i (p i)) y (hVal i) hyi hcy
      (integralLocalHomology 3 (p i)) (loc₀ i)
    have hReadComp :
        readY.comp (loc i) =
          ε (enum i) • pointRead chart (c (enum i)) (p i) (hc (enum i)) :=
      hTransport.trans hs
    have h₁ := LinearMap.congr_fun hReadComp (absTo (p i) v)
    have h₂ := LinearMap.congr_fun (hNormalize (c (enum i)) (p i) (hc (enum i))) v
    exact h₁.trans (congrArg (fun a => ε (enum i) • a) h₂)
  let induced := integralSingularHomologyMap 3 fCont
  let m := ∑ x : V, ε x
  have hSum : (∑ i : Fin k, ε (enum i)) = m := enum.sum_comp ε
  have hInduced : induced = m • (LinearMap.id : H →ₗ[ℤ] H) := by
    ext v
    apply q.injective
    apply r.symm.injective
    change normalize (induced v) = normalize (m • v)
    have hAbsValue : absTo y (induced v) = ∑ i : Fin k, loc i (absTo (p i) v) := by
      simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using LinearMap.congr_fun hAbs v
    calc
      normalize (induced v) = readY (absTo y (induced v)) :=
        (LinearMap.congr_fun (hNormalize cy y hcy) (induced v)).symm
      _ = readY (∑ i : Fin k, loc i (absTo (p i) v)) := congrArg readY hAbsValue
      _ = ∑ i : Fin k, readY (loc i (absTo (p i) v)) :=
        map_sum readY (fun i => loc i (absTo (p i) v)) Finset.univ
      _ = ∑ i : Fin k, ε (enum i) • normalize v :=
        Finset.sum_congr rfl (fun i _ => hSameSign i v)
      _ = (∑ i : Fin k, ε (enum i)) • normalize v :=
        (map_sum (zmultiplesHom _ (normalize v)) (fun i : Fin k => ε (enum i)) Finset.univ).symm
      _ = normalize (m • v) := by
        rw [hSum]
        exact (normalize.toAddMonoidHom.map_zsmul m v).symm
  intro d
  exact unique_integral_scalar q d m hInduced


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereJacobianGivesItsCanonicalIntegralDegree
