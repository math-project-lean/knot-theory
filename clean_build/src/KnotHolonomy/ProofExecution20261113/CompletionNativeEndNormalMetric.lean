import KnotHolonomy.ProofExecution20261113.CompletionNormalVectorBundle
import KnotHolonomy.Family.KnotTubeMap
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B144:BEGIN:NOT_PASS"; e.flush

def endSurface : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool),
    Circle × Completion.PositiveTime → Completion.Surface d :=
  fun {K} d side => if side then Completion.outerOpenSurfaceEnd d else Completion.innerOpenSurfaceEnd d

theorem endSurface_full_value :
    @endSurface = (fun (K : Representative) (d : ImmersedDisk K) (side : Bool) =>
      if side then Completion.outerOpenSurfaceEnd d else Completion.innerOpenSurfaceEnd d) := rfl

def endDiskMap : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.PositiveTime), Model 2 → Completion.Ambient d :=
  fun {K} d side p z => ASDGeometry.openEndMap (d := d) side
    (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (p.1, z), p.2)

theorem endDiskMap_full_value :
    @endDiskMap = (fun (K : Representative) (d : ImmersedDisk K) (side : Bool)
      (p : Circle × Completion.PositiveTime) (z : Model 2) =>
      ASDGeometry.openEndMap (d := d) side
        (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (p.1, z), p.2)) := rfl

theorem endDiskMap_zero : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.PositiveTime),
    endDiskMap d side p 0 = Completion.surfaceMap d (endSurface d side p) := by
  intro K d side p
  cases side <;> simp [endDiskMap, endSurface, ASDGeometry.openEndMap, ASDGeometry.endKnot,
    Completion.outerOpenEnd, Completion.innerOpenEnd, Completion.outerOpenSurfaceEnd,
    Completion.innerOpenSurfaceEnd]

def endNormalAmbient : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      (Model 2) →L[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d (endSurface d side p)) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p => Eq.mp (congrArg
      (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x)
      (endDiskMap_zero d side p))
      (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (endDiskMap d side p) (0 : Model 2))

theorem endNormalAmbient_full_value :
    @endNormalAmbient = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p => Eq.mp (congrArg
        (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x)
        (endDiskMap_zero d side p))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (endDiskMap d side p) (0 : Model 2))) := rfl

def endNormalAmbientTotal : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool), (Circle × Completion.PositiveTime) × Model 2 →
      CompletionNormalQuotientTopology.AmbientTotal d :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side w => Bundle.TotalSpace.mk' (Model 4) (endSurface d side w.1)
      (endNormalAmbient d side w.1 w.2)

theorem endNormalAmbientTotal_full_value :
    @endNormalAmbientTotal = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side w => Bundle.TotalSpace.mk' (Model 4) (endSurface d side w.1)
        (endNormalAmbient d side w.1 w.2)) := rfl

def endNormalLift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      (Model 2) →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p => (CompletionNormalQuotientTransport.completedTangentImage d
      (endSurface d side p)).mkQL.comp (endNormalAmbient d side p)

theorem endNormalLift_full_value :
    @endNormalLift = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p => (CompletionNormalQuotientTransport.completedTangentImage d
        (endSurface d side p)).mkQL.comp (endNormalAmbient d side p)) := rfl

def chartEndLift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.PositiveTime →
      (Model 2) →L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p => (CompletionNormalQuotientLocalFactory.localProjection d a
      (endSurface d side p)).comp (endNormalAmbient d side p)

theorem chartEndLift_full_value :
    @chartEndLift = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p => (CompletionNormalQuotientLocalFactory.localProjection d a
        (endSurface d side p)).comp (endNormalAmbient d side p)) := rfl

def chartEndInverse : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.PositiveTime →
      (Model 2) →L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p => ContinuousLinearMap.inverse (chartEndLift d side a p)

theorem chartEndInverse_full_value :
    @chartEndInverse = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p => ContinuousLinearMap.inverse (chartEndLift d side a p)) := rfl

def chartEndInner : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.PositiveTime →
      Model 2 → Model 2 → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p u v => inner ℝ (chartEndInverse d side a p u) (chartEndInverse d side a p v)

theorem chartEndInner_full_value :
    @chartEndInner = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p u v => inner ℝ (chartEndInverse d side a p u) (chartEndInverse d side a p v)) := rfl

set_option backward.isDefEq.respectTransparency false

private def endKnotTime {K : Representative} (side : Bool)
    (p : Circle × Completion.PositiveTime) :=
  (ASDGeometry.endKnot (K := K) side p.1, p.2)

private theorem endKnotTime_smooth {K : Representative} (side : Bool) :
    ContMDiff Completion.surfaceEndModel Completion.ambientEndModel ∞ (endKnotTime (K := K) side) := by
  exact ((ASDGeometry.endKnot (K := K) side).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

private theorem surfaceMap_endSurface {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.PositiveTime) :
    Completion.surfaceMap d (endSurface d side p) =
      ASDGeometry.openEndMap (d := d) side (endKnotTime (K := K) side p) := by
  cases side <;> simp [endSurface, endKnotTime, ASDGeometry.openEndMap, ASDGeometry.endKnot,
    Completion.outerOpenEnd, Completion.innerOpenEnd, Completion.outerOpenSurfaceEnd,
    Completion.innerOpenSurfaceEnd]

-- The algebraic splitting used below is a proved helper, not an extra input
-- to any public metric declaration. Its actual hypotheses must be discharged
-- by the native end differential and the actual completed tangent image.
private theorem splitQuotient_bijective
    {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (f : A × B →ₗ[ℝ] C) (hf : Function.Bijective f) (S : Submodule ℝ C)
    (hS : ∀ c, c ∈ S ↔ ∃ a : A, f (a, 0) = c) :
    Function.Bijective (fun b : B => S.mkQ (f (0, b))) := by
  constructor
  · intro u v huv
    apply sub_eq_zero.mp
    change S.mkQ (f (0, u)) = S.mkQ (f (0, v)) at huv
    have hp : ((0 : A), u - v) = ((0 : A), u) - ((0 : A), v) := by simp
    have hq : S.mkQ (f (0, u - v)) = 0 := by
      calc
        S.mkQ (f (0, u - v)) = S.mkQ (f ((0, u) - (0, v))) :=
          congrArg (fun x : A × B => S.mkQ (f x)) hp
        _ = 0 := by simp only [map_sub, huv, sub_self]
    have hm : f (0, u - v) ∈ S := by
      exact (Submodule.Quotient.mk_eq_zero S).mp hq
    obtain ⟨a, ha⟩ := (hS _).mp hm
    have he : (a, (0 : B)) = (0, u - v) := hf.1 ha
    have hb := congrArg Prod.snd he
    simpa using hb.symm
  · intro q
    obtain ⟨c, rfl⟩ := S.mkQ_surjective q
    obtain ⟨⟨a, b⟩, rfl⟩ := hf.2 c
    have hs : f (a, 0) ∈ S := (hS _).mpr ⟨a, rfl⟩
    have hz : S.mkQ (f (a, 0)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    refine ⟨b, ?_⟩
    calc
      S.mkQ (f (0, b)) = S.mkQ (f (a, 0)) + S.mkQ (f (0, b)) := by rw [hz, zero_add]
      _ = S.mkQ (f (a, b)) := by rw [← map_add, ← map_add]; simp

private theorem chartEndLift_smoothOn_of_total :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞ (endNormalAmbientTotal d side) →
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndLift d side a)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a ht
  have hv : ∀ v : Model 2,
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, Model 2) ∞
        (fun p => chartEndLift d side a p v)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
    intro v
    have hin : ContMDiffOn Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
        (fun p => endNormalAmbientTotal d side (p, v))
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
      (ht.comp (contMDiff_id.prodMk (contMDiff_const (c := v)))).contMDiffOn
    exact (contMDiff_snd.comp_contMDiffOn
      (CompletionNormalQuotientLocalRegularity.localProjectionTotal_smoothOn d a)).comp hin
      (fun _ hp => hp)
  have hc : ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, Fin 2 → Model 2) ∞
      (fun p i => chartEndLift d side a p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
      ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    contMDiffOn_pi_space.mpr (fun i => hv ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
  exact (CompletionNormalVectorBundle.columnAssembly.toContinuousLinearMap.contMDiff.comp_contMDiffOn hc).congr
    (fun p _ => (CompletionNormalVectorBundle.columnAssembly_reconstruct (chartEndLift d side a p)).symm)

theorem endSurface_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (endSurface d side) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  cases side with
  | false => exact G.innerOpenSurfaceEnd_immersion.contMDiff
  | true => exact G.outerOpenSurfaceEnd_immersion.contMDiff

private theorem endSurfaceRange : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      LinearMap.range (mfderiv Completion.surfaceEndModel (𝓡 4)
        ((ASDGeometry.openEndMap (d := d) side) ∘ (endKnotTime (K := K) side)) p).toLinearMap =
        CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let B := mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d side) p
  have hi : Function.Injective B := by
    cases side with
    | false => exact G.innerOpenSurfaceEnd_immersion.mfderiv_injective (by simp) p
    | true => exact G.outerOpenSurfaceEnd_immersion.mfderiv_injective (by simp) p
  have hd : Module.finrank ℝ (TangentSpace Completion.surfaceEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (endSurface d side p)) := by
    change Module.finrank ℝ (Model 1 × ℝ) = Module.finrank ℝ (Model 2)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  have hb : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  have hs : Completion.surfaceMap d ∘ endSurface d side =
      ASDGeometry.openEndMap (d := d) side ∘ endKnotTime (K := K) side := by
    funext x
    exact surfaceMap_endSurface d side x
  have h1 := mfderiv_comp p
    ((G.surfaceEmbedding.contMDiff (endSurface d side p)).mdifferentiableAt (by simp))
    (((endSurface_smooth d side) p).mdifferentiableAt (by simp))
  rw [hs] at h1
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨B w, ?_⟩
    exact (congrArg (fun f => f w) h1).symm
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb z
    refine ⟨w, ?_⟩
    exact congrArg (fun f => f w) h1

theorem endDiskMap_uncurry_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞
      (Function.uncurry (endDiskMap d side)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  have hTube : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 3) ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2)) :=
    (KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hInput : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2), w.1.2)) :=
    hTube.prodMk (contMDiff_snd.comp contMDiff_fst)
  cases side with
  | false => exact G.innerOpenEnd_immersion.contMDiff.comp hInput
  | true => exact G.outerOpenEnd_immersion.contMDiff.comp hInput

private def endTubeTime {K : Representative} (side : Bool)
    (w : (Circle × Completion.PositiveTime) × Model 2) : UnitS3 × Completion.PositiveTime :=
  (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2), w.1.2)

private theorem endTubeTime_smooth {K : Representative} (side : Bool) :
    ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel ∞
      (endTubeTime (K := K) side) := by
  exact ((KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)

private theorem endTubeTime_mfderiv_apply {K : Representative} (side : Bool)
    (p : Circle × Completion.PositiveTime)
    (u : TangentSpace (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (p, 0)) :
    mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
      (endTubeTime (K := K) side) (p, 0) u =
    (mfderiv KnotHolonomy.Family.KnotTubeMap.sourceModel (𝓡 3)
      (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side))
      (p.1, 0) (u.1.1, u.2), u.1.2) := by
  let coord : (Circle × Completion.PositiveTime) × Model 2 → Circle × Model 2 :=
    fun w => (w.1.1, w.2)
  let clock : (Circle × Completion.PositiveTime) × Model 2 → Completion.PositiveTime :=
    fun w => w.1.2
  have hc : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      KnotHolonomy.Family.KnotTubeMap.sourceModel ∞ coord :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have ht : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ) ∞ clock :=
    contMDiff_snd.comp contMDiff_fst
  have htube := KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)
  have hfirst := (htube.comp hc).mdifferentiableAt (x := (p, 0)) (by simp)
  have htime := ht.mdifferentiableAt (x := (p, 0)) (by simp)
  change mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
    (fun w => (((KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)) ∘ coord) w, clock w)) (p, 0) u = _
  rw [mfderiv_prodMk hfirst htime]
  change ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 3)
      ((KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)) ∘ coord) (p, 0)) u,
    (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ) clock (p, 0)) u) = _
  apply Prod.ext
  · rw [mfderiv_comp (p, 0) ((htube (p.1, 0)).mdifferentiableAt (by simp))
      ((hc (p, 0)).mdifferentiableAt (by simp))]
    have hc1 := (contMDiff_fst.comp contMDiff_fst : ContMDiff
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 1) ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 => w.1.1)).mdifferentiableAt (x := (p, 0)) (by simp)
    have hc2 := (contMDiff_snd : ContMDiff
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 => w.2)).mdifferentiableAt (x := (p, 0)) (by simp)
    change (mfderiv KnotHolonomy.Family.KnotTubeMap.sourceModel (𝓡 3) _ (p.1, 0))
      ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) KnotHolonomy.Family.KnotTubeMap.sourceModel coord (p, 0)) u) = _
    congr 1
    change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) KnotHolonomy.Family.KnotTubeMap.sourceModel
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        (((Prod.fst : Circle × Completion.PositiveTime → Circle) ∘ Prod.fst) w, Prod.snd w)) (p, 0)) u = _
    rw [mfderiv_prodMk hc1 hc2]
    simp only [ContinuousLinearMap.prod_apply, mfderiv_snd]
    rw [mfderiv_comp (p, 0) (mdifferentiableAt_fst) (mdifferentiableAt_fst)]
    simp [mfderiv_fst]
    rfl
  · change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ)
      ((Prod.snd : Circle × Completion.PositiveTime → Completion.PositiveTime) ∘ Prod.fst) (p, 0)) u = _
    rw [mfderiv_comp (p, 0) mdifferentiableAt_snd mdifferentiableAt_fst]
    simp only [mfderiv_fst, mfderiv_snd, ContinuousLinearMap.comp_apply]
    change u.1.2 = u.1.2
    rfl

private theorem endDiskMap_uncurry_factor {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    Function.uncurry (endDiskMap d side) = ASDGeometry.openEndMap (d := d) side ∘ endTubeTime (K := K) side := rfl

private theorem endTubeTime_mfderiv_injective {K : Representative} (side : Bool)
    (p : Circle × Completion.PositiveTime) :
    Function.Injective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
      (endTubeTime (K := K) side) (p, 0)) := by
  intro u v huv
  have ht := congrArg Prod.fst huv
  have hc := congrArg Prod.snd huv
  rw [endTubeTime_mfderiv_apply, endTubeTime_mfderiv_apply] at ht hc
  have hnormal := (KnotHolonomy.Family.KnotTubeMap.tubeMap_mfderiv_zero_bijective
    (ASDGeometry.endKnot (K := K) side) p.1).1 ht
  change ((u.1.1, u.1.2), u.2) = ((v.1.1, v.1.2), v.2)
  exact Prod.ext (Prod.ext (congrArg (fun x : Model 1 × Model 2 => x.1) hnormal) hc)
    (congrArg (fun x : Model 1 × Model 2 => x.2) hnormal)

private theorem endDiskMap_total_mfderiv_bijective : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      Function.Bijective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (p, 0)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  have hs : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (ASDGeometry.openEndMap (d := d) side) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.contMDiff
    | true => exact G.outerOpenEnd_immersion.contMDiff
  have hi : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      (ASDGeometry.openEndMap (d := d) side) (endTubeTime (K := K) side (p, 0))) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.mfderiv_injective (by simp) _
    | true => exact G.outerOpenEnd_immersion.mfderiv_injective (by simp) _
  have hc := mfderiv_comp (p, 0)
    ((hs (endTubeTime (K := K) side (p, 0))).mdifferentiableAt (by simp))
    (((endTubeTime_smooth (K := K) side) (p, 0)).mdifferentiableAt (by simp))
  rw [← endDiskMap_uncurry_factor d side] at hc
  have hf : Function.Injective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
      (Function.uncurry (endDiskMap d side)) (p, 0)) := by
    rw [hc]
    exact hi.comp (endTubeTime_mfderiv_injective side p)
  have hd : Module.finrank ℝ (TangentSpace (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (p, (0 : Model 2))) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (endDiskMap d side p 0)) := by
    change Module.finrank ℝ ((Model 1 × ℝ) × Model 2) = Module.finrank ℝ (Model 4)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf⟩

private theorem endNormalAmbient_vertical : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (p, 0) (0, v) = endNormalAmbient d side p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v
  have hf := ((endDiskMap_uncurry_smooth d side) (p, 0)).mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (I := Completion.surfaceEndModel) (I' := 𝓘(ℝ, Model 2)) (I'' := 𝓡 4) (v := (0, v)) hf
  have hz : (mfderiv Completion.surfaceEndModel (𝓡 4)
      (fun q : Circle × Completion.PositiveTime => endDiskMap d side q 0) p) 0 = 0 := map_zero _
  dsimp only [Function.uncurry, Prod.fst, Prod.snd] at h
  rw [hz, zero_add] at h
  change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
    (Function.uncurry (endDiskMap d side)) (p, 0)) (0, v) =
    (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (endDiskMap d side p) (0 : Model 2)) v at h
  change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
    (Function.uncurry (endDiskMap d side)) (p, 0)) (0, v) =
    (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (endDiskMap d side p) (0 : Model 2)) v
  exact h

private theorem endNormalAmbient_horizontal : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime)
      (a : TangentSpace Completion.surfaceEndModel p),
      mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (p, 0) (a, 0) =
      mfderiv Completion.surfaceEndModel (𝓡 4)
        (Completion.surfaceMap d ∘ endSurface d side) p a := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a
  have hf := ((endDiskMap_uncurry_smooth d side) (p, 0)).mdifferentiableAt (by simp)
  have hs : (fun q : Circle × Completion.PositiveTime => endDiskMap d side q 0) = Completion.surfaceMap d ∘ endSurface d side := by
    funext q
    exact endDiskMap_zero d side q
  have h := mfderiv_prod_eq_add_apply (I := Completion.surfaceEndModel) (I' := 𝓘(ℝ, Model 2)) (I'' := 𝓡 4) (v := (a, 0)) hf
  have hz : (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (endDiskMap d side p) (0 : Model 2)) 0 = 0 := map_zero _
  dsimp only [Function.uncurry, Prod.fst, Prod.snd] at h
  rw [hz, add_zero] at h
  rw [hs] at h
  exact h

private theorem endNormalHorizontalRange : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) c,
      c ∈ CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p) ↔
        ∃ a : TangentSpace Completion.surfaceEndModel p,
          mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
            (Function.uncurry (endDiskMap d side)) (p, 0) (a, 0) = c := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p c
  have hs : Completion.surfaceMap d ∘ endSurface d side =
      ASDGeometry.openEndMap (d := d) side ∘ endKnotTime (K := K) side := by
    funext x
    exact surfaceMap_endSurface d side x
  rw [← endSurfaceRange d side p]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
  · rw [endNormalAmbient_horizontal, hs]
    exact ha
  · rw [endNormalAmbient_horizontal, hs] at ha
    exact ha

private theorem endNormalLift_bijective_of_total : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      let D := mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (p, 0);
      Function.Bijective D →
      (∀ c, c ∈ CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p) ↔
        ∃ a : TangentSpace Completion.surfaceEndModel p, D (a, 0) = c) →
      Function.Bijective (endNormalLift d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p hbij hrange
  have h := splitQuotient_bijective
    (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
      (Function.uncurry (endDiskMap d side)) (p, 0)).toLinearMap hbij
    (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)) hrange
  have heq : (fun v : Model 2 => endNormalLift d side p v) =
      (fun v : Model 2 => (CompletionNormalQuotientTransport.completedTangentImage d
        (endSurface d side p)).mkQ ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
          (Function.uncurry (endDiskMap d side)) (p, 0)) (0, v))) := by
    funext v
    change (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).mkQ
      (endNormalAmbient d side p v) = _
    rw [endNormalAmbient_vertical]
  change Function.Bijective (fun v : Model 2 =>
    (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).mkQ
      ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (p, 0)) (0, v))) at h
  rw [← heq] at h
  exact h

theorem endNormalLift_bijective : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      Function.Bijective (endNormalLift d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  exact endNormalLift_bijective_of_total d side p (endDiskMap_total_mfderiv_bijective d side p)
    (endNormalHorizontalRange d side p)

def endNormalFrame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      (Model 2) ≃L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p =>
      letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p) :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (endSurface d side p)))) :=
          (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).closed_of_finiteDimensional
      (LinearEquiv.ofBijective (endNormalLift d side p).toLinearMap
        (endNormalLift_bijective d side p)).toContinuousLinearEquiv

theorem endNormalFrame_full_value :
    @endNormalFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p =>
        letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p) :
          Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (endSurface d side p)))) :=
            (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).closed_of_finiteDimensional
        (LinearEquiv.ofBijective (endNormalLift d side p).toLinearMap
          (endNormalLift_bijective d side p)).toContinuousLinearEquiv) := rfl

def endFiberInner : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p) →
      CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p) → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p u v => inner ℝ ((endNormalFrame d side p).symm u) ((endNormalFrame d side p).symm v)

theorem endFiberInner_full_value :
    @endFiberInner = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p u v => inner ℝ ((endNormalFrame d side p).symm u) ((endNormalFrame d side p).symm v)) := rfl

def chartEndFrame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (a : Completion.Surface d)
      (hp : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
      (Model 2) ≃L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p a hp => (endNormalFrame d side p).trans
      (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp)

theorem chartEndFrame_full_value :
    @chartEndFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p a hp => (endNormalFrame d side p).trans
        (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp)) := rfl

theorem endNormalFrame_apply : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      endNormalFrame d side p v = endNormalLift d side p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v
  rfl

theorem endFiberInner_native : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (u v : Model 2),
      endFiberInner d side p (endNormalFrame d side p u) (endNormalFrame d side p v) = inner ℝ u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  simp [endFiberInner]

theorem endFiberInner_symmetric : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p)),
      endFiberInner d side p u v = endFiberInner d side p v u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  exact real_inner_comm _ _

theorem endFiberInner_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (v : CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p)),
      v ≠ 0 → 0 < endFiberInner d side p v v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v hv
  apply real_inner_self_pos.mpr
  intro hzero
  apply hv
  exact (endNormalFrame d side p).symm.injective (by simpa using hzero)

theorem endFiberInner_add_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (u v w : CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p)),
      endFiberInner d side p (u + v) w = endFiberInner d side p u w + endFiberInner d side p v w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v w
  simp only [endFiberInner, map_add, inner_add_left]

theorem endFiberInner_smul_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (r : ℝ) (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d (endSurface d side p)),
      endFiberInner d side p (r • u) v = r * endFiberInner d side p u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p r u v
  simp only [endFiberInner, map_smul, real_inner_smul_left]

theorem endFiberInner_chart_formula : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (a : Completion.Surface d)
      (hp : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (u v : Model 2),
      endFiberInner d side p
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp).symm u)
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp).symm v) =
      inner ℝ ((chartEndFrame d side p a hp).symm u) ((chartEndFrame d side p a hp).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a hp u v
  rfl

theorem chartEndLift_actual : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (p : Circle × Completion.PositiveTime)
      (hp : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
      chartEndLift d side a p = (chartEndFrame d side p a hp).toContinuousLinearMap := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a p hp
  apply ContinuousLinearMap.ext
  intro v
  change (CompletionNormalQuotientLocalFactory.localProjection d a (endSurface d side p))
      (endNormalAmbient d side p v) =
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp)
      (endNormalFrame d side p v)
  rw [endNormalFrame_apply]
  change (CompletionNormalQuotientLocalFactory.localProjection d a (endSurface d side p))
      (endNormalAmbient d side p v) =
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp)
      ((CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).mkQ
        (endNormalAmbient d side p v))
  exact (CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ d a (endSurface d side p) hp _).symm

theorem endFiberInner_overlap : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime) (a b : Completion.Surface d)
      (ha : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (hb : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b) (u v : Model 2),
      let T := CompletionNormalVectorBundle.rawTransition d a b (endSurface d side p);
      inner ℝ ((chartEndFrame d side p b hb).symm (T u)) ((chartEndFrame d side p b hb).symm (T v)) =
        inner ℝ ((chartEndFrame d side p a ha).symm u) ((chartEndFrame d side p a ha).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a b ha hb u v
  have htrans : ∀ x : Model 2,
      CompletionNormalVectorBundle.rawTransition d a b (endSurface d side p) x =
        CompletionNormalQuotientLocalFactory.localFiberEquiv d b (endSurface d side p) hb
          ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) ha).symm x) := by
    intro x
    have hq : (CompletionNormalQuotientTransport.completedTangentImage d (endSurface d side p)).mkQ
        (CompletionNormalQuotientLocalFactory.localLift d a (endSurface d side p) x) =
        (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) ha).symm x := by
      apply (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) ha).injective
      rw [CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ,
        CompletionNormalQuotientLocalFactory.localProjection_lift d a (endSurface d side p) ha]
      simp
    change CompletionNormalQuotientLocalFactory.localProjection d b (endSurface d side p)
      (CompletionNormalQuotientLocalFactory.localLift d a (endSurface d side p) x) = _
    rw [← CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ d b (endSurface d side p) hb,
      hq]
  rw [htrans u, htrans v]
  simp [chartEndFrame]

theorem chartEndInner_actual : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (p : Circle × Completion.PositiveTime)
      (hp : endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (u v : Model 2),
      chartEndInner d side a p u v = endFiberInner d side p
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp).symm u)
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (endSurface d side p) hp).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a p hp u v
  rw [endFiberInner_chart_formula d side p a hp]
  simp only [chartEndInner, chartEndInverse, chartEndLift_actual d side a p hp,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]

private theorem chartEndInverse_smoothOn_of_lift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndLift d side a)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) →
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndInverse d side a)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a hl p hp
  have hU : IsOpen ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage (endSurface_smooth d side).continuous
  have hlp := hl.contMDiffAt (hU.mem_nhds hp)
  have hi : ContMDiffAt 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
      ContinuousLinearMap.inverse (chartEndLift d side a p) := by
    rw [chartEndLift_actual d side a p hp]
    exact (contDiffAt_map_inverse (chartEndFrame d side p a hp)).contMDiffAt
  exact (hi.comp p hlp).contMDiffWithinAt

private theorem chartEndInner_smoothOn_of_inverse : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndInverse d side a)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) →
      ∀ u v : Model 2, ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p => chartEndInner d side a p u v)
        ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a hi u v
  have hu := hi.clm_apply (contMDiff_const (c := u)).contMDiffOn
  have hv := hi.clm_apply (contMDiff_const (c := v)).contMDiffOn
  exact (((innerSL ℝ (E := Model 2)).contDiff.contMDiff.comp_contMDiffOn hu).clm_apply hv)

private def endVerticalTangent
    (w : (Circle × Completion.PositiveTime) × Model 2) :
    TangentBundle (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((Circle × Completion.PositiveTime) × Model 2) :=
  ⟨(w.1, 0), (0, w.2)⟩

private theorem endVerticalTangent_smooth :
    ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)).prod 𝓘(ℝ, (Model 1 × ℝ) × Model 2)) ∞
      endVerticalTangent := by
  have h0 : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 1 × ℝ)) ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        (Bundle.zeroSection (Model 1 × ℝ) (TangentSpace Completion.surfaceEndModel)) w.1) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace Completion.surfaceEndModel)).comp contMDiff_fst
  have h1 : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        (⟨(0 : Model 2), w.2⟩ : TangentBundle 𝓘(ℝ, Model 2) (Model 2))) := by
    have hf : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
        (fun w : (Circle × Completion.PositiveTime) × Model 2 => ((0 : Model 2), w.2)) :=
      (contMDiff_const (c := (0 : Model 2))).prodMk contMDiff_snd
    have hf' : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        𝓘(ℝ, Model 2 × Model 2) ∞
        (fun w : (Circle × Completion.PositiveTime) × Model 2 => ((0 : Model 2), w.2)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hf
    change ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Model 2)).symm ∘
        (fun w : (Circle × Completion.PositiveTime) × Model 2 => ((0 : Model 2), w.2)))
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Model 2))).comp hf'
  change ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
    ((Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)).prod 𝓘(ℝ, (Model 1 × ℝ) × Model 2)) ∞
    ((equivTangentBundleProd Completion.surfaceEndModel (Circle × Completion.PositiveTime)
      𝓘(ℝ, Model 2) (Model 2)).symm ∘
      (fun w : (Circle × Completion.PositiveTime) × Model 2 =>
        ((Bundle.zeroSection (Model 1 × ℝ) (TangentSpace Completion.surfaceEndModel)) w.1,
        (⟨(0 : Model 2), w.2⟩ : TangentBundle 𝓘(ℝ, Model 2) (Model 2)))))
  exact contMDiff_equivTangentBundleProd_symm.comp (h0.prodMk h1)

theorem endNormalAmbientTotal_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞ (endNormalAmbientTotal d side) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  have ht : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun w => tangentMap (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (endDiskMap d side)) (endVerticalTangent w)) :=
    ((endDiskMap_uncurry_smooth d side).contMDiff_tangentMap (by simp)).comp endVerticalTangent_smooth
  have heq : ∀ w : (Circle × Completion.PositiveTime) × Model 2,
      Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d) (endNormalAmbientTotal d side w) =
        tangentMap (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
          (Function.uncurry (endDiskMap d side)) (endVerticalTangent w) := by
    intro w
    apply Bundle.TotalSpace.ext
    · exact (endDiskMap_zero d side w.1).symm
    · apply heq_of_eq
      exact (endNormalAmbient_vertical d side w.1 w.2).symm
  have hlift : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun w => Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d)
        (endNormalAmbientTotal d side w)) := by
    convert ht using 1
    funext w
    exact heq w
  intro w
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(endSurface_smooth d side).contMDiffAt.comp w contMDiffAt_fst, ?_⟩
  exact (Bundle.contMDiffAt_totalSpace.mp (hlift w)).2

theorem chartEndLift_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndLift d side a) ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a
  exact chartEndLift_smoothOn_of_total d side a (endNormalAmbientTotal_smooth d side)

theorem chartEndInverse_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartEndInverse d side a) ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a
  exact chartEndInverse_smoothOn_of_lift d side a (chartEndLift_smoothOn d side a)

theorem chartEndInner_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (u v : Model 2),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p => chartEndInner d side a p u v) ((endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a u v
  exact chartEndInner_smoothOn_of_inverse d side a (chartEndInverse_smoothOn d side a) u v

run_cmd do let e ← IO.getStderr; e.putStrLn "B144:INITIAL_DATA:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle
