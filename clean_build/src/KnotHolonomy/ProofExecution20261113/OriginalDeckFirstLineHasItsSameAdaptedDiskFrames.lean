import KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature
import KnotHolonomy.ProofExecution20261113.S4OriginalFirstLineIsParallelOnItsPhysicalDisks
import KnotHolonomy.ProofExecution20261113.OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalProjectedTwoPlaneHasSmoothAdaptedFrames

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

open Bundle
open scoped BigOperators InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckFirstLineHasItsSameAdaptedDiskFrames

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Disk := EuclideanSpace ℝ (Fin 2)
private abbrev Model := ASDSectors.SU2Model
private abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B809:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a54ca274980a_B809_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def diskEmbedding : Disk →L[ℝ] E4 :=
  (show Disk →ₗ[ℝ] E4 from
    { toFun := fun z => !₂[z 0,z 1,0,0]
      map_add' := by
        intro z w
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro r z
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> simp }).toContinuousLinearMap

open S4StereographicMetric in
private theorem disk_is_on_axis (c : Bool) (z : Disk) :
    sphereMap c (diskEmbedding z) ∈ RoundS4CyclicGeometry.axis := by
  change (sigma c (diskEmbedding z)) 3 = 0 ∧ (sigma c (diskEmbedding z)) 4 = 0
  cases c with
  | false =>
    change 2 * diskEmbedding z (2 : Fin 4) / denominator (diskEmbedding z) = 0 ∧
      2 * diskEmbedding z (3 : Fin 4) / denominator (diskEmbedding z) = 0
    simp [diskEmbedding]
  | true =>
    change 2 * reflection (diskEmbedding z) (2 : Fin 4) / denominator (diskEmbedding z) = 0 ∧
      2 * reflection (diskEmbedding z) (3 : Fin 4) / denominator (diskEmbedding z) = 0
    simp [reflection, diskEmbedding]

private theorem smooth_complex_composition (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Model →L[ℂ] Ambient n) × (Ambient n →L[ℂ] Model) =>
      p.1.comp p.2) := by
  let B : (Model →L[ℂ] Ambient n) →L[ℝ] (Ambient n →L[ℂ] Model) →L[ℝ] (Ambient n →L[ℂ] Ambient n) :=
    (ContinuousLinearMap.compL ℂ (Ambient n) Model (Ambient n)).bilinearRestrictScalars ℝ
  exact B.isBoundedBilinearMap.contDiff

private theorem same_projection_smooth (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (J : (p : Sphere) → E.Fiber p →L[ℂ] Ambient n)
    (R : (p : Sphere) → Ambient n →L[ℂ] E.Fiber p)
    (hRead : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Model →L[ℂ] Ambient n) ∞
        (fun p => (J p).comp (t.symmL ℂ p)) t.baseSet ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Model) ∞
        (fun p => (t.continuousLinearMapAt ℂ p).comp (R p)) t.baseSet) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Ambient n) ∞ (fun p => (J p).comp (R p)) := by
  intro p
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hp : p ∈ t.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Model E.Fiber p
  have hJ := ((hRead p).1 p hp).contMDiffAt (t.open_baseSet.mem_nhds hp)
  have hR := ((hRead p).2 p hp).contMDiffAt (t.open_baseSet.mem_nhds hp)
  have hComp := (smooth_complex_composition n).comp_contMDiffAt (hJ.prodMk_space hR)
  apply hComp.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hp] with z hz
  apply ContinuousLinearMap.ext
  intro w
  change J z (R z w) =
    J z (t.symmL ℂ z (t.continuousLinearMapAt ℂ z (R z w)))
  rw [t.symmL_continuousLinearMapAt (R := ℂ) hz]

private theorem same_projection_rank_two (E : ASDSectors.NativeSU2Bundle.{u} Sphere) (n : ℕ)
    (p : Sphere) (J : E.Fiber p →L[ℂ] Ambient n) (R : Ambient n →L[ℂ] E.Fiber p)
    (hLeft : ∀ v, R (J v) = v) :
    Module.finrank ℂ (LinearMap.range (J.comp R).toLinearMap) = 2 := by
  have hRange : LinearMap.range (J.comp R).toLinearMap = LinearMap.range J.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact ⟨R w,rfl⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨J v,?_⟩
      change J (R (J v)) = J v
      rw [hLeft]
  let t := S4LocalTwistedCharts.fundamentalChart E p
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt Model E.Fiber p
  have hJ : Function.Injective J := Function.LeftInverse.injective hLeft
  calc
    _ = Module.finrank ℂ (LinearMap.range J.toLinearMap) :=
      congrArg (fun V : Submodule ℂ (Ambient n) => Module.finrank ℂ V) hRange
    _ = Module.finrank ℂ (E.Fiber p) := (LinearEquiv.ofInjective J.toLinearMap hJ).finrank_eq.symm
    _ = Module.finrank ℂ Model := (t.linearEquivAt ℂ p hp).finrank_eq
    _ = 2 := finrank_euclideanSpace_fin

run_cmd recordBoundary "SAME_TWO_FIXED_DISKS_AND_FINITE_PROJECTOR"

private theorem chart_field_along_disk {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : Disk → Sphere} (hq : ContMDiff 𝓘(ℝ, Disk) (𝓡 4) ∞ q)
    {T : Set Sphere} (hT : IsOpen T) {g : Sphere → G}
    (hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, G) ∞ g T) {x : Disk} (hx : q x ∈ T) :
    ContMDiffAt 𝓘(ℝ, Disk) 𝓘(ℝ, G) ∞ (g ∘ q) x :=
  ((hg (q x) hx).contMDiffAt (hT.mem_nhds hx)).comp x hq.contMDiffAt

private theorem native_readback_along_disk (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {n : ℕ} {q : Disk → Sphere} (hq : ContMDiff 𝓘(ℝ, Disk) (𝓡 4) ∞ q)
    (R : (p : Sphere) → Ambient n →L[ℂ] E.Fiber p)
    (hR : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient n →L[ℂ] Model) ∞
        (fun p => (t.continuousLinearMapAt ℂ p).comp (R p)) t.baseSet)
    {U : Set Disk} (hU : IsOpen U) {v : Disk → Ambient n} (hv : ContDiffOn ℝ ∞ v U) :
    ContMDiffOn 𝓘(ℝ, Disk) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun x => Bundle.TotalSpace.mk' Model (q x) (R (q x) (v x))) U := by
  intro x hx
  let t := S4LocalTwistedCharts.fundamentalChart E (q x)
  have hqt : q x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt Model E.Fiber (q x)
  have hRead := chart_field_along_disk hq t.open_baseSet (hR (q x)) hqt
  let C := ContinuousLinearMap.restrictScalarsL ℂ (Ambient n) Model ℝ ℝ
  have hEval := (C.contDiff.comp_contMDiffAt hRead).clm_apply
    ((hv x hx).contDiffAt (hU.mem_nhds hx)).contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (t.contMDiffAt_iff (t.mem_source.mpr hqt)).mpr
  refine ⟨hq.contMDiffAt,?_⟩
  apply hEval.congr_of_eventuallyEq
  filter_upwards [(t.open_baseSet.preimage hq.continuous).mem_nhds hqt] with y hy
  exact (t.continuousLinearMapAt_apply_of_mem ℂ hy (R (q y) (v y))).symm

private theorem total_space_of_range_cast (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {x y : Sphere} (h : y = x) (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y) (v : E.Fiber x) :
    Bundle.TotalSpace.mk' Model y (g v) = Bundle.TotalSpace.mk' Model x
      ((Eq.mp (congrArg (fun p : Sphere => E.Fiber x ≃ₗᵢ[ℂ] E.Fiber p) h) g) v) := by
  subst y
  rfl

private theorem read_total_column_along_disk (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {n : ℕ} {q : Disk → Sphere} (hq : ContMDiff 𝓘(ℝ, Disk) (𝓡 4) ∞ q)
    (J : (p : Sphere) → E.Fiber p →L[ℂ] Ambient n)
    (hJ : ∀ a : Sphere,
      let t := S4LocalTwistedCharts.fundamentalChart E a;
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Model →L[ℂ] Ambient n) ∞
        (fun p => (J p).comp (t.symmL ℂ p)) t.baseSet)
    (v : (x : Disk) → E.Fiber (q x))
    (hv : ContMDiff 𝓘(ℝ, Disk) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun x => Bundle.TotalSpace.mk' Model (q x) (v x))) :
    ContDiff ℝ ∞ (fun x => J (q x) (v x)) := by
  apply ContMDiff.contDiff
  intro x
  let t := S4LocalTwistedCharts.fundamentalChart E (q x)
  have hqt : q x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt Model E.Fiber (q x)
  have hCoordinates :=
    ((t.contMDiffAt_iff (t.mem_source.mpr hqt)).mp hv.contMDiffAt).2
  have hJAt := chart_field_along_disk hq t.open_baseSet (hJ (q x)) hqt
  let C := ContinuousLinearMap.restrictScalarsL ℂ Model (Ambient n) ℝ ℝ
  have hEval := (C.contDiff.comp_contMDiffAt hJAt).clm_apply hCoordinates
  apply hEval.congr_of_eventuallyEq
  filter_upwards [(t.open_baseSet.preimage hq.continuous).mem_nhds hqt] with y hy
  change J (q y) (v y) = J (q y) (t.symmL ℂ (q y) (t ⟨q y,v y⟩).2)
  rw [← t.continuousLinearMapAt_apply_of_mem ℂ hy (v y),
    t.symmL_continuousLinearMapAt (R := ℂ) hy]

private theorem operator_smooth_from_columns {n : ℕ}
    (C : Disk → Ambient n →L[ℂ] Ambient n)
    (h : ∀ w, ContDiff ℝ ∞ (fun x => C x w)) :
    ContDiff ℝ ∞ C := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let πi (i : Fin n) : Ambient n →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin n => ℂ) i
  have hTerm (i : Fin n) : ContDiff ℝ ∞ (fun x => (πi i).smulRight (C x (b i))) := by
    let l := (ContinuousLinearMap.smulRightL ℂ (Ambient n) (Ambient n) (πi i)).restrictScalars ℝ
    exact l.contDiff.comp (h (b i))
  have hs := ContDiff.sum (s := Finset.univ) fun i _ => hTerm i
  have hValue : C = (fun x => ∑ i, (πi i).smulRight (C x (b i))) := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    calc
      _ = C x (∑ i, w i • b i) := congrArg (C x) (b.sum_repr w).symm
      _ = _ := by
        simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply]
        rfl
  rw [hValue]
  exact hs

run_cmd recordBoundary "ACTUAL_TOTAL_SPACE_LIFT_AND_FINITE_COLUMN_SMOOTHNESS"

private theorem spectral_projection_hermitian {G : Type u} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (D : G ≃ₗᵢ[ℂ] G) (b : Basis (Fin 2) ℂ G)
    (a c : ℂ) (hDistinct : a ≠ c)
    (hFirst : D (b 0) = a • b 0) (hSecond : D (b 1) = c • b 1) :
    let p : G →ₗ[ℂ] G := (a-c)⁻¹ • D.toLinearEquiv.toLinearMap -
      ((a-c)⁻¹ * c) • LinearMap.id;
    ∀ v w, inner ℂ (p v) w = inner ℂ v (p w) := by
  intro p
  have hScaleSelf := D.inner_map_map (b 0) (b 0)
  rw [hFirst, inner_smul_left, inner_smul_right] at hScaleSelf
  have hUnit : (starRingEnd ℂ) a * a = 1 := by
    apply mul_right_cancel₀ (inner_self_ne_zero.mpr (b.ne_zero 0))
    simpa only [mul_assoc, one_mul] using hScaleSelf
  have hConj : (starRingEnd ℂ) a ≠ 0 := by
    intro h
    rw [h,zero_mul] at hUnit
    exact zero_ne_one hUnit
  have hScalar : (starRingEnd ℂ) a * c ≠ 1 := by
    intro h
    exact hDistinct (mul_left_cancel₀ hConj (hUnit.trans h.symm))
  have hCross : inner ℂ (b 0) (b 1) = 0 := by
    by_contra hne
    have h := D.inner_map_map (b 0) (b 1)
    rw [hFirst, hSecond, inner_smul_left, inner_smul_right] at h
    apply hScalar
    apply mul_right_cancel₀ hne
    simpa only [mul_assoc,one_mul] using h
  have hCross' : inner ℂ (b 1) (b 0) = 0 := inner_eq_zero_symm.mp hCross
  have h0 : p (b 0) = b 0 := by
    change (a-c)⁻¹ • D (b 0) - ((a-c)⁻¹ * c) • b 0 = b 0
    rw [hFirst,smul_smul,← sub_smul,← mul_sub,inv_mul_cancel₀ (sub_ne_zero.mpr hDistinct),one_smul]
  have h1 : p (b 1) = 0 := by
    change (a-c)⁻¹ • D (b 1) - ((a-c)⁻¹ * c) • b 1 = 0
    rw [hSecond,smul_smul,sub_self]
  have hExpansion (v : G) : b.repr v 0 • b 0 + b.repr v 1 • b 1 = v := by
    simpa only [Fin.sum_univ_two] using b.sum_repr v
  have hP (v : G) : p v = b.repr v 0 • b 0 := calc
    _ = p (b.repr v 0 • b 0 + b.repr v 1 • b 1) := congrArg p (hExpansion v).symm
    _ = _ := by rw [map_add,map_smul,map_smul,h0,h1,smul_zero,add_zero]
  have hRight (v : G) : inner ℂ (b 0) v = b.repr v 0 * inner ℂ (b 0) (b 0) := calc
    _ = inner ℂ (b 0) (b.repr v 0 • b 0 + b.repr v 1 • b 1) :=
      congrArg (inner ℂ (b 0)) (hExpansion v).symm
    _ = _ := by rw [inner_add_right,inner_smul_right,inner_smul_right,hCross,mul_zero,add_zero]
  have hLeft (v : G) : inner ℂ v (b 0) = (starRingEnd ℂ) (b.repr v 0) * inner ℂ (b 0) (b 0) := calc
    _ = inner ℂ (b.repr v 0 • b 0 + b.repr v 1 • b 1) (b 0) :=
      congrArg (fun z => inner ℂ z (b 0)) (hExpansion v).symm
    _ = _ := by rw [inner_add_left,inner_smul_left,inner_smul_left,hCross',mul_zero,add_zero]
  intro v w
  rw [hP v,hP w,inner_smul_left,inner_smul_right,hRight w,hLeft v]
  ring

private theorem transported_hermitian {G : Type u} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {n : ℕ} (J : G →L[ℂ] Ambient n) (R : Ambient n →L[ℂ] G)
    (hAdj : ∀ v w, inner ℂ (J v) w = inner ℂ v (R w))
    (p : G →ₗ[ℂ] G) (hp : ∀ v w, inner ℂ (p v) w = inner ℂ v (p w))
    (v w : Ambient n) :
    inner ℂ (J (p (R v))) w = inner ℂ v (J (p (R w))) := calc
  _ = inner ℂ (p (R v)) (R w) := hAdj _ _
  _ = inner ℂ (R v) (p (R w)) := hp _ _
  _ = (starRingEnd ℂ) (inner ℂ (p (R w)) (R v)) := (inner_conj_symm _ _).symm
  _ = _ := by rw [← hAdj (p (R w)) v]; exact inner_conj_symm _ _

private theorem ambient_line_laws {G : Type u} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {n : ℕ} (J : G →L[ℂ] Ambient n) (R : Ambient n →L[ℂ] G)
    (hAdj : ∀ v w, inner ℂ (J v) w = inner ℂ v (R w))
    (hLeft : ∀ v, R (J v) = v)
    (p : G →ₗ[ℂ] G) (hpIdem : p.comp p = p)
    (hpHerm : ∀ v w, inner ℂ (p v) w = inner ℂ v (p w))
    (hpRank : Module.finrank ℂ (LinearMap.range p) = 1)
    (L : Ambient n →L[ℂ] Ambient n) (hL : ∀ w, L w = J (p (R w))) :
    L.comp L = L ∧ (∀ v w, inner ℂ (L v) w = inner ℂ v (L w)) ∧
    Module.finrank ℂ (LinearMap.range L.toLinearMap) = 1 ∧
    (J.comp R).comp L = L ∧ L.comp (J.comp R) = L := by
  have hIdem (v : G) : p (p v) = p v := congrArg (fun f : G →ₗ[ℂ] G => f v) hpIdem
  let j : (LinearMap.range p) →ₗ[ℂ] Ambient n := J.toLinearMap.comp (LinearMap.range p).subtype
  have hJ : Function.Injective J := Function.LeftInverse.injective hLeft
  have hj : Function.Injective j := by
    intro v w h
    exact Subtype.ext (hJ h)
  have hRange : LinearMap.range L.toLinearMap = LinearMap.range j := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨⟨p (R v),⟨R v,rfl⟩⟩,(hL v).symm⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨w,hw⟩ := v.property
      refine ⟨J w,?_⟩
      change L (J w) = J (v : G)
      rw [hL,hLeft,hw]
  have hRank : Module.finrank ℂ (LinearMap.range L.toLinearMap) = 1 := calc
    _ = Module.finrank ℂ (LinearMap.range j) :=
      congrArg (fun Q : Submodule ℂ (Ambient n) => Module.finrank ℂ Q) hRange
    _ = Module.finrank ℂ (LinearMap.range p) := (LinearEquiv.ofInjective j hj).finrank_eq.symm
    _ = 1 := hpRank
  refine ⟨?_,?_,hRank,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change L (L v) = L v
    simp only [hL,hLeft,hIdem]
  · intro v w
    rw [hL v,hL w]
    exact transported_hermitian J R hAdj p hpHerm v w
  · apply ContinuousLinearMap.ext
    intro v
    change J (R (L v)) = L v
    simp only [hL,hLeft]
  · apply ContinuousLinearMap.ext
    intro v
    change L (J (R v)) = L v
    simp only [hL,hLeft]

run_cmd recordBoundary "NATIVE_UNITARY_EIGENLINE_AND_SAME_AMBIENT_LINE_PROJECTOR"

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_original_deck_first_line_has_its_same_adapted_disk_frames :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun w : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
        Bundle.TotalSpace.mk' ASDSectors.SU2Model
          (RoundS4CyclicGeometry.sphereRotate θ w.proj) (lift w.proj w.snd)) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
    ∀ (n : ℕ),
      let F := EuclideanSpace ℂ (Fin n);
      ∀ (J : (q : S4) → E.Fiber q →L[ℂ] F)
        (R : (q : S4) → F →L[ℂ] E.Fiber q),
        (∀ (q : S4) (v : E.Fiber q) (w : F),
          inner ℂ (J q v) w = inner ℂ v (R q w)) →
        (∀ (q : S4) (v : E.Fiber q), R q (J q v) = v) →
        (∀ a : S4,
          let e := S4LocalTwistedCharts.fundamentalChart E a;
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ASDSectors.SU2Model →L[ℂ] F) ∞
            (fun q => (J q).comp (e.symmL ℂ q)) e.baseSet ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, F →L[ℂ] ASDSectors.SU2Model) ∞
            (fun q => (e.continuousLinearMapAt ℂ q).comp (R q)) e.baseSet) →
        ∀ c : Bool,
          let X := EuclideanSpace ℝ (Fin 2);
          let emb := fun x : X =>
            (!₂[x 0, x 1, 0, 0] : S4StereographicMetric.E4);
          let q := fun x : X => S4StereographicMetric.sphereMap c (emb x);
          let U := Metric.ball (0 : X) 2;
          ∃ hfix : ∀ x : X, q x ∈ RoundS4CyclicGeometry.axis,
            let qAxis := fun x : X => (⟨q x, hfix x⟩ : Axis);
            let P := fun x : X => (J (q x)).comp (R (q x));
            let L := fun x : X =>
              (eigFirst - eigOther)⁻¹ •
                ((J (q x)).comp
                  ((d (qAxis x)).toContinuousLinearEquiv.toContinuousLinearMap.comp (R (q x))) -
                    eigOther • P x);
            ContDiff ℝ ∞ L ∧
            ∃ (e : Fin 2 → X → F) (s : Fin 2 → (x : X) → E.Fiber (q x)),
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (e i) U ∧
                ContMDiffOn 𝓘(ℝ, X) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
                  (fun x => Bundle.TotalSpace.mk' ASDSectors.SU2Model (q x) (s i x)) U) ∧
              ∀ x ∈ U,
                Orthonormal ℂ (fun i : Fin 2 => e i x) ∧
                (∀ i : Fin 2, P x (e i x) = e i x ∧ s i x = R (q x) (e i x)) ∧
                L x (e 0 x) = e 0 x ∧ L x (e 1 x) = 0 ∧
                Orthonormal ℂ (fun i : Fin 2 => s i x) ∧
                proj (qAxis x) (s 0 x) = s 0 x ∧ proj (qAxis x) (s 1 x) = 0 ∧
                ∀ v : E.Fiber (q x), (∑ i : Fin 2, inner ℂ (s i x) v • s i x) = v := by
  intro E A hA hC S4 Axis E5 V M Adapted ν ell hPos hLt θ eigFirst eigOther lift d hEigen
    hAdapted hLift proj n F J R hAdj hLeft hRead
  have hB774 :=
    S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature.the_actual_deck_generator_has_its_intrinsic_first_line_curvature
      E A hA hC ν ell hPos hLt lift hEigen hAdapted
  have hDistinct : eigFirst ≠ eigOther := hB774.1
  have hHermitianNative (p : Axis) : ∀ v w : E.Fiber (p : S4),
      inner ℂ (proj p v) w = inner ℂ v (proj p w) := by
    obtain ⟨b,hFirst,hSecond⟩ := hEigen p
    exact spectral_projection_hermitian (d p) b eigFirst eigOther hDistinct hFirst hSecond
  run_tac do liftM (recordBoundary "SAME_B774_NATIVE_PROJECTOR")
  intro c X emb q U
  have hq : ContMDiff 𝓘(ℝ, X) (𝓡 4) ∞ q :=
    (S4StereographicMetric.sphereMap_smooth c ∞).comp diskEmbedding.contDiff.contMDiff
  let hfix (x : X) : q x ∈ RoundS4CyclicGeometry.axis := disk_is_on_axis c x
  refine ⟨hfix,?_⟩
  intro qAxis P L
  let D := fun x : X => (J (q x)).comp
    ((d (qAxis x)).toContinuousLinearEquiv.toContinuousLinearMap.comp (R (q x)))
  have hP : ContDiff ℝ ∞ P := ((same_projection_smooth E n J R hRead).comp hq).contDiff
  have hDColumn (w : F) : ContDiff ℝ ∞ (fun x : X => D x w) := by
    have hInitial : ContMDiff 𝓘(ℝ, X) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
        (fun x => Bundle.TotalSpace.mk' Model (q x) (R (q x) w)) := by
      rw [← contMDiffOn_univ]
      exact native_readback_along_disk E hq R (fun a => (hRead a).2) isOpen_univ
        (contDiffOn_const (c := w))
    let v (x : X) := d (qAxis x) (R (q x) w)
    have hv : ContMDiff 𝓘(ℝ, X) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
        (fun x => Bundle.TotalSpace.mk' Model (q x) (v x)) := by
      convert hLift.comp hInitial using 1
      funext x
      exact (total_space_of_range_cast E (RoundS4CyclicGeometry.axis_fixed θ (q x) (hfix x))
        (lift (q x)) (R (q x) w)).symm
    exact read_total_column_along_disk E hq J (fun a => (hRead a).1) v hv
  have hD : ContDiff ℝ ∞ D := operator_smooth_from_columns D hDColumn
  have hL : ContDiff ℝ ∞ L := (hD.sub (hP.const_smul eigOther)).const_smul (eigFirst-eigOther)⁻¹
  have hLValue (x : X) (w : F) : L x w = J (q x) (proj (qAxis x) (R (q x) w)) := by
    change (eigFirst-eigOther)⁻¹ •
      (J (q x) (d (qAxis x) (R (q x) w)) - eigOther • J (q x) (R (q x) w)) =
        J (q x) ((eigFirst-eigOther)⁻¹ • d (qAxis x) (R (q x) w) -
          ((eigFirst-eigOther)⁻¹ * eigOther) • R (q x) w)
    rw [map_sub,map_smul,map_smul,smul_sub,smul_smul]
  run_tac do liftM (recordBoundary "THE_LITERAL_D_IS_SMOOTH_AFTER_THE_SAME_J_R")
  have hPIdem (x : X) : (P x).comp (P x) = P x := by
    apply ContinuousLinearMap.ext
    intro w
    change J (q x) (R (q x) (J (q x) (R (q x) w))) = J (q x) (R (q x) w)
    rw [hLeft]
  have hPHerm (x : X) (v w : F) : inner ℂ (P x v) w = inner ℂ v (P x w) :=
    transported_hermitian (J (q x)) (R (q x)) (hAdj (q x))
      LinearMap.id (fun _ _ => rfl) v w
  have hPRank (x : X) : Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = 2 :=
    same_projection_rank_two E n (q x) (J (q x)) (R (q x)) (hLeft (q x))
  have hLLaws (x : X) :=
    ambient_line_laws (J (q x)) (R (q x)) (hAdj (q x)) (hLeft (q x)) (proj (qAxis x))
      (hB774.2.1 (qAxis x)).1 (hHermitianNative (qAxis x)) (hB774.2.1 (qAxis x)).2.2 (L x) (hLValue x)
  obtain ⟨a,b,ha,hb,hFrame⟩ :=
    OriginalProjectedTwoPlaneHasSmoothAdaptedFrames.same_projected_two_plane_has_its_smooth_line_adapted_frame
      2 n 1 3 (by norm_num) (by norm_num) P
      ⟨hP.contDiffOn,fun x _ => ⟨hPIdem x,hPHerm x⟩⟩ (fun x _ => hPRank x)
      L ⟨hL.contDiffOn,fun x _ => ⟨(hLLaws x).1,(hLLaws x).2.1⟩⟩ (fun x _ => (hLLaws x).2.2)
  have hRadius : ((1 + 3) / 2 : ℝ) = 2 := by norm_num
  rw [hRadius] at ha hb hFrame
  let e : Fin 2 → X → F := fun i x => (![a x,b x] : Fin 2 → F) i
  let s : Fin 2 → (x : X) → E.Fiber (q x) := fun i x => R (q x) (e i x)
  have he (i : Fin 2) : ContDiffOn ℝ ∞ (e i) U := by
    fin_cases i
    · exact ha
    · exact hb
  have hs (i : Fin 2) : ContMDiffOn 𝓘(ℝ, X) ((𝓡 4).prod 𝓘(ℝ, Model)) ∞
      (fun x => Bundle.TotalSpace.mk' Model (q x) (s i x)) U :=
    native_readback_along_disk E hq R (fun a => (hRead a).2) Metric.isOpen_ball (he i)
  refine ⟨hL,e,s,fun i => ⟨he i,hs i⟩,?_⟩
  intro x hx
  obtain ⟨hON,hPa,hPb,hExpand,hLa,hLb⟩ := hFrame x hx
  have hFixed (i : Fin 2) : P x (e i x) = e i x := by
    fin_cases i
    · exact hPa
    · exact hPb
  have hInner (v w : E.Fiber (q x)) :
      inner ℂ (J (q x) v) (J (q x) w) = inner ℂ v w :=
    (hAdj (q x) v (J (q x) w)).trans (by rw [hLeft])
  have hJSe (i : Fin 2) : J (q x) (s i x) = e i x := hFixed i
  have hOnNative : Orthonormal ℂ (fun i : Fin 2 => s i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← hInner,hJSe i,hJSe j]
    exact (orthonormal_iff_ite.mp hON) i j
  have hProj (i : Fin 2) : proj (qAxis x) (s i x) = R (q x) (L x (e i x)) := by
    rw [hLValue,hLeft]
  refine ⟨hON,fun i => ⟨hFixed i,rfl⟩,hLa,hLb,hOnNative,?_,?_,?_⟩
  · exact (hProj 0).trans (congrArg (R (q x)) hLa)
  · rw [hProj 1,show L x (e 1 x) = 0 from hLb,map_zero]
  · intro v
    apply (Function.LeftInverse.injective (hLeft (q x)) : Function.Injective (J (q x)))
    have hCoeff (i : Fin 2) : inner ℂ (s i x) v = inner ℂ (e i x) (J (q x) v) := by
      rw [← hInner,hJSe]
    calc
      _ = ∑ i : Fin 2, inner ℂ (e i x) (J (q x) v) • e i x := by
        simp only [map_sum,map_smul,hCoeff,hJSe]
      _ = P x (J (q x) v) := by
        simpa [Fin.sum_univ_two,e] using (hExpand (J (q x) v)).symm
      _ = _ := by
        change J (q x) (R (q x) (J (q x) v)) = J (q x) v
        rw [hLeft]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalDeckFirstLineHasItsSameAdaptedDiskFrames
