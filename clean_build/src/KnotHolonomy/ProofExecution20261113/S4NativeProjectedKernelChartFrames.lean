import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeProjectedKernelChartFrames

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B628:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ba72c3a91bb1_B628_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B628" then
    IO.FS.withFile "B628_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Column := Fin 2 × Fin 2
private abbrev Physical := EuclideanSpace ℂ Column

private def frameRead {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (cols : Column → X) : X →ₗ[ℂ] Physical :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (innerSL ℂ (cols i)).toLinearMap)

private def frameUnread {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (cols : Column → X) : Physical →ₗ[ℂ] X where
  toFun z := ∑ j : Column, z j • cols j
  map_add' z w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem read_unread {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {cols : Column → X} (h : Orthonormal ℂ cols) (z : Physical) :
    frameRead cols (frameUnread cols z) = z := by
  apply PiLp.ext
  intro i
  change inner ℂ (cols i) (∑ j : Column, z j • cols j) = z i
  exact h.inner_right_fintype (fun j => z j) i

private def onPair {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (L R : X →ₗ[ℂ] Y) : WithLp 2 (X × X) →ₗ[ℂ] WithLp 2 (Y × Y) :=
  (WithLp.linearEquiv 2 ℂ (Y × Y)).symm.toLinearMap.comp
    ((L.prodMap R).comp (WithLp.linearEquiv 2 ℂ (X × X)).toLinearMap)

private theorem pair_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set E4} {f g : E4 → X} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (f x, g x) : WithLp 2 (X × X))) O :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hf.prodMk hg)

private theorem operator_smooth_of_values {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {O : Set E4} {T : E4 → X →L[ℂ] Y}
    (h : ∀ v : X, ContDiffOn ℝ ∞ (fun x => T x v) O) :
    ContDiffOn ℝ ∞ T O := by
  let b := Module.finBasis ℂ X
  let coord (i : Fin (Module.finrank ℂ X)) : X →L[ℂ] ℂ :=
    (b.coord i).toContinuousLinearMap
  let insert (i : Fin (Module.finrank ℂ X)) : Y →L[ℝ] (X →L[ℂ] Y) :=
    (ContinuousLinearMap.smulRightL ℂ X Y (coord i)).restrictScalars ℝ
  have hInsert (i : Fin (Module.finrank ℂ X)) :
      ContDiffOn ℝ ∞ (fun p => insert i (T p (b i))) O :=
    (insert i).contDiff.comp_contDiffOn (h (b i))
  have hSum : ContDiffOn ℝ ∞ (fun p => ∑ i, insert i (T p (b i))) O :=
    ContDiffOn.sum (fun i _ => hInsert i)
  refine hSum.congr (fun p _ => ?_)
  apply ContinuousLinearMap.ext
  intro v
  have hb := congrArg (T p) (b.sum_repr v)
  rw [map_sum] at hb
  simp only [map_smul] at hb
  simpa only [sum_apply, insert, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    coord, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply] using hb.symm

private theorem sphere_pair_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Bool) {O : Set E4} (z : X) :
    ContMDiffOn 𝓘(ℝ, E4) ((𝓡 4).prod 𝓘(ℝ, X)) ∞ (fun x => (sphereMap c x, z)) O :=
  (sphereMap_smooth c ∞).contMDiffOn.prodMk contMDiffOn_const

run_cmd recordBoundary "FINITE_LINEAR_SMOOTH_FRAME_INTERFACES"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_native_projection_has_smooth_two_way_physical_chart_coordinates.{u} :
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
let VP := TwistedPlus E;
let VM := TwistedMinus E;
∀ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  let F := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P : S4 → F →L[ℂ] F),
    (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
      let Uplus := S4LocalTwistedCharts.plusBase E a b;
      let Uminus := S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
      let B := Fin 2 × Fin 2;
      let C₄ := EuclideanSpace ℂ B;
      let p := sphereMap c;
      let cp := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let cm := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let coordP := fun (y : S4) (z : TwistedPlus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C₄);
      let coordM := fun (y : S4) (z : TwistedMinus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C₄);
      let invP := fun (y : S4) (z : C₄) => ∑ j : B, z j • cp j y;
      let invM := fun (y : S4) (z : C₄) => ∑ j : B, z j • cm j y;
      let Pair := WithLp 2 (C₄ × C₄);
      IsOpen O ∧
      ∃ (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
        (∀ x ∈ O, ∀ z w : C₄, G x (WithLp.toLp 2 (z,w)) =
          Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
        (∀ x ∈ O, ∀ z w : C, H x (Xi (WithLp.toLp 2 (z,w))) =
          WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
        (∀ x ∈ O, ∀ v : Pair, H x (G x v) = v) ∧
        (∀ x ∈ O, ∀ v : F, G x (H x v) = P (p x) v) ∧
        (∀ x ∈ O, ∀ (z : VP (p x)) (w : VM (p x)),
          G x (WithLp.toLp 2 (coordP (p x) z,coordM (p x) w)) =
            Xi (WithLp.toLp 2 (IP (p x) z,IM (p x) w))) := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro VP VM n C F IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
    a b c Uplus Uminus O B C₄ p cp cm coordP coordM invP invM Pair
  have hChart : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ p := sphereMap_smooth c ∞
  have hOpen : IsOpen O :=
    ((plus_base_open E a b).inter (minus_base_open E a b)).preimage hChart.continuous
  have hColumnsP := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
  have hColumnsM := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
  have hSmoothP := S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b
  have hSmoothM := S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b
  run_tac do liftM (recordBoundary "EXACT_B227_B231_CHART_FIELDS")
  let forwardLinear (x : E4) : Pair →ₗ[ℂ] F :=
    Xi.toLinearEquiv.toLinearMap.comp
      (onPair ((IP (p x)).toLinearMap.comp (frameUnread (fun j => cp j (p x))))
        ((IM (p x)).toLinearMap.comp (frameUnread (fun j => cm j (p x)))))
  let reverseLinear (x : E4) : F →ₗ[ℂ] Pair :=
    (onPair ((frameRead (fun j => cp j (p x))).comp (JP (p x)))
      ((frameRead (fun j => cm j (p x))).comp (JM (p x)))).comp
      Xi.toLinearEquiv.symm.toLinearMap
  let G (x : E4) : Pair →L[ℂ] F := (forwardLinear x).toContinuousLinearMap
  let H (x : E4) : F →L[ℂ] Pair := (reverseLinear x).toContinuousLinearMap
  have hGFull (x : E4) (v : Pair) :
      G x v = Xi (WithLp.toLp 2
        (IP (p x) (invP (p x) (WithLp.ofLp v).1), IM (p x) (invM (p x) (WithLp.ofLp v).2))) := rfl
  have hHFull (x : E4) (v : F) :
      H x v = WithLp.toLp 2 (coordP (p x) (JP (p x) (WithLp.ofLp (Xi.symm v)).1),
        coordM (p x) (JM (p x) (WithLp.ofLp (Xi.symm v)).2)) := rfl
  have hGValue (x : E4) (z w : C₄) :
      G x (WithLp.toLp 2 (z, w)) =
        Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w))) :=
    hGFull x (WithLp.toLp 2 (z, w))
  have hHValue (x : E4) (z w : C) :
      H x (Xi (WithLp.toLp 2 (z, w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w)) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hHFull x (Xi (WithLp.toLp 2 (z, w)))
  run_tac do liftM (recordBoundary "SAME_LINEAR_VALUES")
  have hGPlus (z : C₄) : ContDiffOn ℝ ∞ (fun x => IP (p x) (invP (p x) z)) O := by
    have hIn := sphere_pair_smooth c (O := O) z
    have hMap : ContMDiffOn 𝓘(ℝ, E4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => Bundle.TotalSpace.mk' TensorModel (E := VP) (p x) (invP (p x) z)) O :=
      hSmoothP.2.comp hIn (fun _ hx => ⟨hx.1, mem_univ _⟩)
    exact (hIPSm.comp_contMDiffOn hMap).contDiffOn
  have hGMinus (z : C₄) : ContDiffOn ℝ ∞ (fun x => IM (p x) (invM (p x) z)) O := by
    have hIn := sphere_pair_smooth c (O := O) z
    have hMap : ContMDiffOn 𝓘(ℝ, E4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => Bundle.TotalSpace.mk' TensorModel (E := VM) (p x) (invM (p x) z)) O :=
      hSmoothM.2.comp hIn (fun _ hx => ⟨hx.2, mem_univ _⟩)
    exact (hIMSm.comp_contMDiffOn hMap).contDiffOn
  have hHPlus (z : C) : ContDiffOn ℝ ∞ (fun x => coordP (p x) (JP (p x) z)) O := by
    have hIn := sphere_pair_smooth c (O := O) z
    have hMap : ContMDiffOn 𝓘(ℝ, E4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => Bundle.TotalSpace.mk' TensorModel (E := VP) (p x) (JP (p x) z)) O :=
      hJPSm.comp_contMDiffOn hIn
    exact (hSmoothP.1.comp hMap (fun _ hx => hx.1)).contDiffOn
  have hHMinus (z : C) : ContDiffOn ℝ ∞ (fun x => coordM (p x) (JM (p x) z)) O := by
    have hIn := sphere_pair_smooth c (O := O) z
    have hMap : ContMDiffOn 𝓘(ℝ, E4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun x => Bundle.TotalSpace.mk' TensorModel (E := VM) (p x) (JM (p x) z)) O :=
      hJMSm.comp_contMDiffOn hIn
    exact (hSmoothM.1.comp hMap (fun _ hx => hx.2)).contDiffOn
  have hGSmooth : ContDiffOn ℝ ∞ G O := by
    apply operator_smooth_of_values
    intro v
    let XiR : WithLp 2 (C × C) →L[ℝ] F :=
      Xi.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have he := XiR.contDiff.comp_contDiffOn
      (pair_smooth (hGPlus (WithLp.ofLp v).1) (hGMinus (WithLp.ofLp v).2))
    exact he.congr (fun x _ => hGFull x v)
  have hHSmooth : ContDiffOn ℝ ∞ H O := by
    apply operator_smooth_of_values
    intro v
    exact (pair_smooth (hHPlus (WithLp.ofLp (Xi.symm v)).1)
      (hHMinus (WithLp.ofLp (Xi.symm v)).2)).congr (fun x _ => hHFull x v)
  run_tac do liftM (recordBoundary "SAME_B231_TWO_WAY_SMOOTH_OPERATORS")
  have hReadInvP (y : S4) (hy : y ∈ Uplus) (z : C₄) :
      coordP y (invP y z) = z :=
    read_unread (hColumnsP.2 y hy).1 z
  have hReadInvM (y : S4) (hy : y ∈ Uminus) (z : C₄) :
      coordM y (invM y z) = z :=
    read_unread (hColumnsM.2 y hy).1 z
  have hInvReadP (y : S4) (hy : y ∈ Uplus) (z : VP y) :
      invP y (coordP y z) = z := ((hColumnsP.2 y hy).2 z).1
  have hInvReadM (y : S4) (hy : y ∈ Uminus) (z : VM y) :
      invM y (coordM y z) = z := ((hColumnsM.2 y hy).2 z).1
  refine ⟨hOpen, G, H, hGSmooth, hHSmooth, (fun x _ => hGValue x), (fun x _ => hHValue x), ?_, ?_, ?_⟩
  · intro x hx v
    let z := (WithLp.ofLp v).1
    let w := (WithLp.ofLp v).2
    change H x (G x (WithLp.toLp 2 (z, w))) = WithLp.toLp 2 (z, w)
    rw [hGValue, hHValue, hJP, hJM, hReadInvP (p x) hx.1, hReadInvM (p x) hx.2]
  · intro x hx v
    let z := (WithLp.ofLp (Xi.symm v)).1
    let w := (WithLp.ofLp (Xi.symm v)).2
    have hValue : Xi (WithLp.toLp 2 (z, w)) = v := Xi.apply_symm_apply v
    rw [← hValue, hHValue, hGValue, hInvReadP (p x) hx.1, hInvReadM (p x) hx.2]
    exact (hP (p x) z w).symm
  · intro x hx z w
    rw [hGValue, hInvReadP (p x) hx.1, hInvReadM (p x) hx.2]

run_cmd recordBoundary "SAME_HG_GH_AND_NATIVE_EIGENFIELD_VALUES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeProjectedKernelChartFrames
