import KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraph

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 156000
set_option synthInstance.maxHeartbeats 5900000
set_option synthInstance.maxSize 7800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativePointRows)
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules (originalNativeSobolevSubmodule)

open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (weakArrow)
open private extend_graph mixed extend_slice from
  KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraphCorrections

universe u v

private theorem the_fixed_arrow_graph_carries_every_correction_on_the_same_target.{w} :
    ∀ {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {G : Type w} (arr : G → X → X → Prop) (R : G → Submodule ℝ (Y × Y)),
    (∀ u y, (0,y) ∈ R u → y = 0) →
    let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
    Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    ∀ (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y), (∀ x z, B x z = B z x) →
    let f := fun x => A x + (1 / 2 : ℝ) • B x x
    (∀ u x y, arr u x y → (f x, f y) ∈ R u) →
    ∃ V : (X → X) → Y →ₗ[ℝ] Y,
      V id = LinearMap.id ∧
      (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) ∧
      (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (V F)) ∧
      (∀ F, Ad F → ∀ x, V F (f x) = f (F x)) ∧
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) ∧
      ∀ (D : Set X) (g : X → Y),
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
        (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
        (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := by
  classical
  intro X Y _ _ _ _ G arr R hzero Ad hid hcomp hinv A B hsym f hw
  have raw (F : X → X) : ∃ L : Y →ₗ[ℝ] Y, Ad F → ∀ x, L (f x) = f (F x) := by
    by_cases hF : Ad F
    · obtain ⟨u,hu⟩ := hF
      obtain ⟨L,hL⟩ := extend_graph (R u) (hzero u)
      exact ⟨L, fun _ x => hL _ _ (hw u _ _ (hu x))⟩
    · exact ⟨0, fun h => (hF h).elim⟩
  choose W hW using raw
  let S := Submodule.span ℝ (range f)
  let P := S.subtype.comp S.subtype.leftInverse
  have hP (y : Y) (hy : y ∈ S) : P y = y :=
    congrArg S.subtype (LinearMap.leftInverse_apply_of_inj S.ker_subtype (⟨y,hy⟩ : S))
  have hPy (y : Y) : P y ∈ S := (S.subtype.leftInverse y).property
  have hPf (x : X) : P (f x) = f x := hP _ (Submodule.subset_span (mem_range_self x))
  let V := fun F => (W F).comp P + ((LinearMap.id : Y →ₗ[ℝ] Y) - P)
  have hV (F : X → X) (hF : Ad F) (x : X) : V F (f x) = f (F x) := by
    change W F (P (f x)) + (f x - P (f x)) = _
    rw [hPf, sub_self, add_zero, hW _ hF]
  have hfix (F : X → X) (y : Y) (hy : P y = 0) : V F y = y := by
    change W F (P y) + (y - P y) = y
    rw [hy, map_zero, zero_add, sub_zero]
  have hext (L N : Y →ₗ[ℝ] Y) (hf : ∀ x, L (f x) = N (f x))
      (hker : ∀ y, P y = 0 → L y = N y) : L = N := by
    have hS : S ≤ (L-N).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf x))
    apply LinearMap.ext
    intro y
    have hy : L (P y) = N (P y) := sub_eq_zero.mp (LinearMap.mem_ker.mp (hS (hPy y)))
    have he := hker (y-P y) (by rw [map_sub, hP _ (hPy y), sub_self])
    rw [map_sub, map_sub, hy] at he
    simpa only [sub_add_cancel] using congrArg (fun z => z + N (P y)) he
  have hI : V id = LinearMap.id := hext _ _ (hV id hid) (hfix id)
  have hmul (F H : X → X) (hF : Ad F) (hH : Ad H) : V (F ∘ H) = (V F).comp (V H) := by
    apply hext
    · intro x
      rw [LinearMap.comp_apply, hV _ hH, hV _ hF, hV _ (hcomp F H hF hH), Function.comp_apply]
    · intro y hy
      rw [LinearMap.comp_apply, hfix H y hy, hfix F y hy, hfix (F ∘ H) y hy]
  refine ⟨V,hI,hmul,?_,hV,?_,extend_slice Ad hid hcomp hinv V hI hmul⟩
  · intro F H hF hH hh
    have hl : Function.LeftInverse (V H) (V F) := by
      intro y
      change (V H).comp (V F) y = y
      rw [← hmul H F hH hF, hh, hI, LinearMap.id_apply]
    exact hl.injective
  · intro F hF U hU p z
    have hb (x v w : X) : B v w = f (x+v+w)-f (x+v)-f (x+w)+f x :=
      mixed A B hsym x v w
    rw [hb 0 p z, map_add (V F), map_sub (V F), map_sub (V F),
      hV _ hF, hV _ hF, hV _ hF, hV _ hF]
    rw [hU (0+p) z, hU 0 p, hU 0 z]
    exact (hb (F 0) (U p) (U z)).symm

theorem the_fixed_physical_arrow_carries_the_quadratic_term_and_every_correction :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let TF := ASDClosedGraph.TwoForm E
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    S.GeometryConditions → (∀ q : P, 0 < φ q) →
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (incl : X → S.Configuration)
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ y : Y, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
      WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (B x x) = 0) →
    let raw := fun x : X => T x + (1/2:ℝ) • B x x
    (∀ x : X, ∀ᵐ p ∂μ, (Φ (incl x)).val 0 p =
        φ p • ((WithLp.ofLp (raw x).val).2 0 p)) →
    let L := T - σ.comp (q.comp T)
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    let arr := fun (u : S.Gauge) (x y : X) => weakArrow S u (incl x) (incl y)
    (∀ x z, B x z = B z x) →
    let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
    Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    ∃ V : (X → X) → Y →ₗ[ℝ] Y,
      V id = LinearMap.id ∧
      (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) ∧
      (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (V F)) ∧
      (∀ F, Ad F → ∀ x, V F (f x) = f (F x)) ∧
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) ∧
      ∀ (D : Set X) (g : X → Y),
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
        (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
        (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro ad basis TF Low hG hφ Φ hΦ X _ _ incl Y targetFrame Aall hi hrow V T B q σ hq hσ hB raw hraw L f
    arr hsym Ad hid hcomp hinv
  obtain ⟨R,hzero,hw⟩ :=
    OriginalOneFixedArrowSuppliesThePhysicalTargetGraph.the_measured_projection_and_the_given_weak_arrow_give_the_actual_high_target_graph
      S hG hφ Φ hΦ X incl Y targetFrame Aall hi hrow T B q σ hq hσ hB hraw
  exact the_fixed_arrow_graph_carries_every_correction_on_the_same_target
    arr R hzero hid hcomp hinv L B hsym hw

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let TF := ASDClosedGraph.TwoForm E
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    S.GeometryConditions → (∀ q : P, 0 < φ q) →
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (incl : X → S.Configuration)
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ y : Y, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
      WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (B x x) = 0) →
    let raw := fun x : X => T x + (1/2:ℝ) • B x x
    (∀ x : X, ∀ᵐ p ∂μ, (Φ (incl x)).val 0 p =
        φ p • ((WithLp.ofLp (raw x).val).2 0 p)) →
    let L := T - σ.comp (q.comp T)
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    let arr := fun (u : S.Gauge) (x y : X) => weakArrow S u (incl x) (incl y)
    (∀ x z, B x z = B z x) →
    let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
    Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    ∃ V : (X → X) → Y →ₗ[ℝ] Y,
      V id = LinearMap.id ∧
      (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) ∧
      (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (V F)) ∧
      (∀ F, Ad F → ∀ x, V F (f x) = f (F x)) ∧
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) ∧
      ∀ (D : Set X) (g : X → Y),
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
        (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
        (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := the_fixed_physical_arrow_carries_the_quadratic_term_and_every_correction.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraphCorrections
