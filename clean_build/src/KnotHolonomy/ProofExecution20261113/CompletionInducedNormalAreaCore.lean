import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity
import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTrivialization
import KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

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

namespace KnotHolonomy.ProofExecution20261113.CompletionInducedNormalArea
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

def surfaceTangentCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ p : Completion.Surface d, TangentSpace (𝓡 2) p ≃L[ℝ] Model 2 :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p => (trivializationAt (Model 2) (TangentSpace (𝓡 2)) p).continuousLinearEquivAt ℝ p (mem_baseSet_trivializationAt _ _ p)

private theorem surfaceTangentCoordinates_whole_value :
@surfaceTangentCoordinates = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p => (trivializationAt (Model 2) (TangentSpace (𝓡 2)) p).continuousLinearEquivAt ℝ p (mem_baseSet_trivializationAt _ _ p)) := by
  rfl

def surfaceTangentFrame :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ p : Completion.Surface d, Fin 2 → TangentSpace (𝓡 2) p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p i => (surfaceTangentCoordinates d p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i)

private theorem surfaceTangentFrame_whole_value :
@surfaceTangentFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p i => (surfaceTangentCoordinates d p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rfl

def normalAreaCoefficient :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ p : Completion.Surface d, ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p =>
let t := surfaceTangentFrame d p;
let L := CompletionNormalQuotientLocalFactory.localLift d p p;
G.ambientOrientation.topForm (Completion.surfaceMap d p)
  ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0), mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), L (EuclideanSpace.basisFun (Fin 2) ℝ 0), L (EuclideanSpace.basisFun (Fin 2) ℝ 1)] /
G.surfaceOrientation.topForm p t

private theorem normalAreaCoefficient_whole_value :
@normalAreaCoefficient = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p =>
let t := surfaceTangentFrame d p;
let L := CompletionNormalQuotientLocalFactory.localLift d p p;
G.ambientOrientation.topForm (Completion.surfaceMap d p)
  ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0), mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), L (EuclideanSpace.basisFun (Fin 2) ℝ 0), L (EuclideanSpace.basisFun (Fin 2) ℝ 1)] /
G.surfaceOrientation.topForm p t) := by
  rfl

def normalArea :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ p : Completion.Surface d, CompletionNormalQuotientTransport.CompletedNormalFiber d p →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d p →L[ℝ] ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p =>
let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p (CompletionNormalQuotientLocalFactory.localBaseSet_self d p);
let l0 := (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).comp C.toContinuousLinearMap;
let l1 := (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).comp C.toContinuousLinearMap;
normalAreaCoefficient d p • (l0.smulRight l1 - l1.smulRight l0)

private theorem normalArea_whole_value :
@normalArea = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun p =>
let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p (CompletionNormalQuotientLocalFactory.localBaseSet_self d p);
let l0 := (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).comp C.toContinuousLinearMap;
let l1 := (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).comp C.toContinuousLinearMap;
normalAreaCoefficient d p • (l0.smulRight l1 - l1.smulRight l0)) := by
  rfl

def rawNormalFrame :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a : Completion.Surface d) (i : Fin 2) (p : Completion.Surface d), CompletionNormalQuotientTransport.CompletedNormalFiber d p :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a i p => if hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a then
 (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).symm (EuclideanSpace.basisFun (Fin 2) ℝ i) else 0

private theorem rawNormalFrame_whole_value :
@rawNormalFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
fun a i p => if hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a then
 (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).symm (EuclideanSpace.basisFun (Fin 2) ℝ i) else 0) := by
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:DATA_END:NOT_PASS"; e.flush

private def normalContraction {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W) (n0 n1 : W) :
    V [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (((omega.domDomCongr ((Equiv.swap (0 : Fin 4) 2).trans
      (Equiv.swap (1 : Fin 4) 3))).curryLeft n0).curryLeft n1).compLinearMap L

private theorem normalContraction_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W) (n0 n1 : W)
    (v : Fin 2 → V) :
    normalContraction omega L n0 n1 v = omega ![L (v 0), L (v 1), n0, n1] := by
  simp only [normalContraction, AlternatingMap.compLinearMap_apply,
    AlternatingMap.curryLeft_apply_apply, AlternatingMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.trans_apply, Equiv.swap_apply_def]

/-- Fixing the actual two tangent columns leaves an alternating normal form. -/
private def tangentContraction {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 : W) :
    W [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (omega.curryLeft u0).curryLeft u1

private theorem tangentContraction_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 n0 n1 : W) :
    tangentContraction omega u0 u1 ![n0, n1] = omega ![u0, u1, n0, n1] := by
  simp only [tangentContraction, AlternatingMap.curryLeft_apply_apply]

private theorem tangentContraction_self_left {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 n : W) :
    tangentContraction omega u0 u1 ![u0, n] = 0 := by
  rw [tangentContraction_apply]
  exact omega.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private theorem tangentContraction_self_right {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 n : W) :
    tangentContraction omega u0 u1 ![u1, n] = 0 := by
  rw [tangentContraction_apply]
  exact omega.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

private theorem tangentContraction_annihilate_span {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 n : W) (a b : ℝ) :
    tangentContraction omega u0 u1 ![a • u0 + b • u1, n] = 0 := by
  let T := tangentContraction omega u0 u1
  have h0 : T.curryLeft u0 = 0 := by
    ext v
    rw [AlternatingMap.curryLeft_apply_apply]
    have hv : Matrix.vecCons u0 v = ![u0, v 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact tangentContraction_self_left omega u0 u1 (v 0)
  have h1 : T.curryLeft u1 = 0 := by
    ext v
    rw [AlternatingMap.curryLeft_apply_apply]
    have hv : Matrix.vecCons u1 v = ![u1, v 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact tangentContraction_self_right omega u0 u1 (v 0)
  have ht : T.curryLeft (a • u0 + b • u1) = 0 := by
    rw [map_add, map_smul, map_smul, h0, h1]
    simp
  change T.curryLeft (a • u0 + b • u1) ![n] = 0
  rw [ht]
  rfl

private theorem tangentContraction_add_span {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 x n : W) (a b : ℝ) :
    tangentContraction omega u0 u1 ![x + (a • u0 + b • u1), n] =
      tangentContraction omega u0 u1 ![x, n] := by
  let T := tangentContraction omega u0 u1
  have ht : T.curryLeft (a • u0 + b • u1) = 0 := by
    ext v
    rw [AlternatingMap.curryLeft_apply_apply]
    have hv : Matrix.vecCons (a • u0 + b • u1) v = ![a • u0 + b • u1, v 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact tangentContraction_annihilate_span omega u0 u1 (v 0) a b
  change T.curryLeft (x + (a • u0 + b • u1)) ![n] = T.curryLeft x ![n]
  rw [map_add, ht, add_zero]

private theorem tangentContraction_swap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 x y : W) :
    tangentContraction omega u0 u1 ![x, y] =
      -tangentContraction omega u0 u1 ![y, x] := by
  have h := (tangentContraction omega u0 u1).map_swap ![x, y]
    (i := 0) (j := 1) (by decide)
  have hs : (fun i : Fin 2 => (![x, y] : Fin 2 → W) (Equiv.swap 0 1 i)) = ![y, x] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  change tangentContraction omega u0 u1
    (fun i : Fin 2 => (![x, y] : Fin 2 → W) (Equiv.swap 0 1 i)) =
      -tangentContraction omega u0 u1 ![x, y] at h
  rw [hs] at h
  linarith

private theorem tangentContraction_add_span_right {W : Type*} [AddCommGroup W] [Module ℝ W]
    (omega : W [⋀^Fin 4]→ₗ[ℝ] ℝ) (u0 u1 x y : W) (a b : ℝ) :
    tangentContraction omega u0 u1 ![x, y + (a • u0 + b • u1)] =
      tangentContraction omega u0 u1 ![x, y] := by
  rw [tangentContraction_swap omega u0 u1 x (y + (a • u0 + b • u1)),
    tangentContraction_add_span omega u0 u1 y x a b,
    tangentContraction_swap omega u0 u1 x y]

private theorem alternating_model_two (f : (Model 2) [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (x y : Model 2) :
    f ![x, y] = f (EuclideanSpace.basisFun (Fin 2) ℝ) *
      (x 0 * y 1 - x 1 * y 0) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hf := f.eq_smul_basis_det b
  conv_lhs => rw [hf]
  simp [b, Basis.det_apply, Basis.toMatrix_apply, Matrix.det_fin_two,
    EuclideanSpace.basisFun_repr, mul_comm]

private theorem continuousTopForm_basis_ne_zero {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (e : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (hf : f ≠ 0) : f e ≠ 0 := by
  have h : f.toAlternatingMap ≠ 0 := by
    intro hz
    apply hf
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    simpa using hz
  exact (AlternatingMap.map_basis_ne_zero_iff e f.toAlternatingMap).2 h

private theorem selected_surface_topForm_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d, G.surfaceOrientation.topForm p (surfaceTangentFrame d p) ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  let C := surfaceTangentCoordinates d p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  have hb := continuousTopForm_basis_ne_zero b (G.surfaceOrientation.topForm p)
    (G.surfaceOrientation.nonvanishing p)
  simpa [surfaceTangentFrame, b, C, Module.Basis.coe_map, Function.comp_def] using hb

private theorem alternating_frame_proportional {V : Type*} [AddCommGroup V]
    [Module ℝ V] (e : Basis (Fin 2) ℝ V)
    (f g : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v : Fin 2 → V) :
    f v * g e = f e * g v := by
  have hf : f v = f e * e.det v := by
    conv_lhs => rw [f.eq_smul_basis_det e]
    rfl
  have hg : g v = g e * e.det v := by
    conv_lhs => rw [g.eq_smul_basis_det e]
    rfl
  rw [hf, hg]
  ring

private theorem coefficient_frame_identity : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : Completion.Surface d) (t : Fin 2 → TangentSpace (𝓡 2) p),
      normalAreaCoefficient d p * G.surfaceOrientation.topForm p t =
        G.ambientOrientation.topForm (Completion.surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
            CompletionNormalQuotientLocalFactory.localLift d p p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
            CompletionNormalQuotientLocalFactory.localLift d p p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p t
  let C := surfaceTangentCoordinates d p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  let L := CompletionNormalQuotientLocalFactory.localLift d p p
  let f := normalContraction (G.ambientOrientation.topForm (Completion.surfaceMap d p)).toAlternatingMap
    (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap
    (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) (L (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let g := (G.surfaceOrientation.topForm p).toAlternatingMap
  have hp := alternating_frame_proportional b f g t
  have hden : g b ≠ 0 := continuousTopForm_basis_ne_zero b (G.surfaceOrientation.topForm p)
    (G.surfaceOrientation.nonvanishing p)
  have he : normalAreaCoefficient d p = f b / g b := by
    simp [normalAreaCoefficient, surfaceTangentFrame, f, g, b, C, L, G,
      normalContraction_apply, Module.Basis.coe_map, Function.comp_def]
  rw [he]
  have hg : g t = G.surfaceOrientation.topForm p t := rfl
  have hf : f t = G.ambientOrientation.topForm (Completion.surfaceMap d p)
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
        L (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        L (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
    exact normalContraction_apply _ _ _ _ _
  rw [← hg, ← hf]
  field_simp
  nlinarith [hp]

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:FRAME_RATIO_END:NOT_PASS"; e.flush

private theorem exists_positive_surface_frame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d, ∃ t : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p t := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  let t := surfaceTangentFrame d p
  have ht : G.surfaceOrientation.topForm p t ≠ 0 := selected_surface_topForm_ne_zero d p
  by_cases hp : 0 < G.surfaceOrientation.topForm p t
  · exact ⟨t, hp⟩
  · refine ⟨![-t 0, t 1], ?_⟩
    let F := (G.surfaceOrientation.topForm p).toAlternatingMap
    have hv : (![t 0, t 1] : Fin 2 → TangentSpace (𝓡 2) p) = t := by
      funext i
      fin_cases i <;> rfl
    have he' : F ![-t 0, t 1] = -F ![t 0, t 1] := by
      change F.curryLeft (-t 0) ![t 1] = -F.curryLeft (t 0) ![t 1]
      simp only [map_neg, AlternatingMap.neg_apply]
    have he : G.surfaceOrientation.topForm p ![-t 0, t 1] =
        -G.surfaceOrientation.topForm p t := by
      change G.surfaceOrientation.topForm p ![-t 0, t 1] =
        -G.surfaceOrientation.topForm p ![t 0, t 1] at he'
      rw [hv] at he'
      exact he'
    rw [he]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) ht)

private theorem nonzero_surface_frame_independent : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : Completion.Surface d) (t : Fin 2 → TangentSpace (𝓡 2) p),
      G.surfaceOrientation.topForm p t ≠ 0 → LinearIndependent ℝ t := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p t ht
  by_contra hi
  exact ht ((G.surfaceOrientation.topForm p).toAlternatingMap.map_linearDependent t hi)

private theorem continuousTopForm_apply_basis_det {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (b : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (u : Fin n → V) :
    f u = f b * b.det u := by
  have h := f.toAlternatingMap.eq_smul_basis_det b
  have hv := congrArg (fun a : V [⋀^Fin n]→ₗ[ℝ] ℝ => a u) h
  exact hv

set_option backward.isDefEq.respectTransparency false in
/-- On the actual extended-chart target, the B104 chartFrame is a
linearly independent family. -/
private theorem chartFrame_linearIndependent {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    LinearIndependent ℝ (chartFrame a x) := by
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hx).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] using hinv0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv
  change LinearIndependent ℝ (fun i : Fin n =>
    mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin n) ℝ i)))
  simpa [b, Module.Basis.coe_map, Function.comp_def] using b.linearIndependent.map'
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).toLinearMap
    (LinearMap.ker_eq_bot.mpr hinv)

/-- The actual chartFrame packaged as a basis on the chart target. -/
private def chartFrameBasis {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Basis (Fin n) ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x)) :=
  basisOfLinearIndependentOfCardEqFinrank' (chartFrame a x) (chartFrame_linearIndependent a x hx) (by
    change Fintype.card (Fin n) = Module.finrank ℝ (Model n)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ n).symm)

private theorem chartFrameBasis_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    chartFrameBasis a x hx i = chartFrame a x i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (chartFrame a x) _ _) i


private theorem orientation_chart_coefficient_ne_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    O.topForm ((extChartAt (𝓡 n) a).symm x) (chartFrame a x) ≠ 0 := by
  have h := continuousTopForm_basis_ne_zero (chartFrameBasis a x hx)
    (O.topForm ((extChartAt (𝓡 n) a).symm x)) (O.nonvanishing _)
  have he : (chartFrameBasis a x hx : Fin n → _) = chartFrame a x := by
    funext i
    exact chartFrameBasis_apply a x hx i
  simpa only [he] using h

/-- The B104 chartFrame transported to its original point. -/
private def chartFrameAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    Fin n → TangentSpace (𝓡 n) y :=
  fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) ((extChartAt (𝓡 n) a).left_inv hy))
    (chartFrame a ((extChartAt (𝓡 n) a) y) i)

private theorem orientation_chartFrameAt_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    O.topForm y (chartFrameAt a y hy) =
      O.topForm ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) y))
        (chartFrame a ((extChartAt (𝓡 n) a) y)) := by
  have hg : ∀ (x y : M) (e : x = y) (u : Fin n → TangentSpace (𝓡 n) x),
      O.topForm y (fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) e) (u i)) = O.topForm x u := by
    intro x y e u
    cases e
    rfl
  exact hg _ _ ((extChartAt (𝓡 n) a).left_inv hy) _

private theorem orientation_chartFrameAt_ne_zero {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) : O.topForm y (chartFrameAt a y hy) ≠ 0 := by
  rw [orientation_chartFrameAt_eq]
  exact orientation_chart_coefficient_ne_zero O a _ ((extChartAt (𝓡 n) a).map_source hy)


private theorem chartFrameAt_eq_symmL {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    chartFrameAt a y hy i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ y
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := a) (x := y) (by simpa using hy)
  have hv := congrArg (fun L => L (EuclideanSpace.basisFun (Fin n) ℝ i)) h
  have hcast : ∀ (x y : M) (h : x = y) (v : TangentSpace (𝓡 n) x),
      Eq.mp (congrArg (TangentSpace (𝓡 n)) h) v = v := by
    intro x y h v
    cases h
    rfl
  simp only [chartFrameAt, chartFrame, hcast]
  change mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm
    ((extChartAt (𝓡 n) a) y) (EuclideanSpace.basisFun (Fin n) ℝ i) = _
  convert! hv.symm using 1 <;> simp [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] <;> rfl


private theorem orientation_eval_chart_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (u : Fin n → TangentSpace (𝓡 n) y) :
    O.topForm y u = O.topForm y (chartFrameAt a y hy) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a) ⟨y, u i⟩).2) := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hb : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
  let C := e.continuousLinearEquivAt ℝ y hb
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map C.symm.toLinearEquiv
  have hbasis : (b : Fin n → TangentSpace (𝓡 n) y) = chartFrameAt a y hy := by
    funext i
    rw [chartFrameAt_eq_symmL]
    change C.symm (EuclideanSpace.basisFun (Fin n) ℝ i) = e.symmL ℝ y _
    exact congrFun (e.symm_continuousLinearEquivAt_eq hb) _
  have h := continuousTopForm_apply_basis_det b (O.topForm y) u
  rw [hbasis] at h
  have hd : b.det u = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => (e ⟨y, u i⟩).2) := by
    dsimp only [b]
    rw [Module.Basis.det_map]
    congr 1
  rw [hd] at h
  exact h


private def localChartFrame {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (a x : M) (i : Fin n) : TangentSpace (𝓡 n) x :=
  if hx : x ∈ (extChartAt (𝓡 n) a).source then chartFrameAt a x hx i else 0

private theorem localChartFrame_smoothOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a : M) (i : Fin n) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => Bundle.TotalSpace.mk' (Model n) x (localChartFrame a x i))
      (extChartAt (𝓡 n) a).source := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  intro x hx
  have hx' : x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have hm : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n →L[ℝ] Model n)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model n →L[ℝ] Model n) y (e.symmL ℝ y)) x :=
    e.contMDiffAt_symmL hx'
  have hv : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model n) (E := fun _ : M => Model n) y
        (EuclideanSpace.basisFun (Fin n) ℝ i)) x := by
    rw [Bundle.contMDiffAt_section]
    exact contMDiffAt_const
  have he : ContMDiffWithinAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model n) y
        (e.symmL ℝ y (EuclideanSpace.basisFun (Fin n) ℝ i)))
      (extChartAt (𝓡 n) a).source x := (hm.clm_bundle_apply hv).contMDiffWithinAt
  apply he.congr
  · intro y hy
    simp only [localChartFrame, dif_pos hy, chartFrameAt_eq_symmL, e]
  · simp only [localChartFrame, dif_pos hx, chartFrameAt_eq_symmL, e]

private theorem modelBasisDet_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun v : Fin n → Model n =>
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) := by
  simp only [Basis.det_apply, Matrix.det_apply, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  fun_prop

private theorem orientation_eval_total_smoothAt {n : ℕ} {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace X] [ChartedSpace (Model 2) X] [IsManifold (𝓡 2) ∞ X]
    (O : SmoothOrientation (n := n) M) (s : X → M) (x₀ : X)
    (u : ∀ x, Fin n → TangentSpace (𝓡 n) (s x))
    (hs : ContMDiffAt (𝓡 2) (𝓡 n) ∞ s x₀)
    (hu : ∀ i, ContMDiffAt (𝓡 2) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => Bundle.TotalSpace.mk' (Model n) (s x) (u x i)) x₀) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => O.topForm (s x) (u x)) x₀ := by
  let a := s x₀
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let c := fun x i => (e ⟨s x, u x i⟩).2
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ, Fin n → Model n) ∞ c x₀ := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact (Bundle.contMDiffAt_totalSpace.mp (hu i)).2
  have hd : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (c x)) x₀ :=
    (modelBasisDet_contDiff n).contDiffAt.contMDiffAt.comp x₀ hc
  have ha : a ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source a
  have ha' := (extChartAt (𝓡 n) a).map_source ha
  have hcoeff := ((O.coefficients_smooth a).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ha')).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt.comp x₀ hs)
  have hp := hcoeff.mul hd
  apply hp.congr_of_eventuallyEq
  have hmem : ∀ᶠ x in 𝓝 x₀, s x ∈ (extChartAt (𝓡 n) a).source :=
    hs.continuousAt ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
  filter_upwards [hmem] with x hx
  have h := orientation_eval_chart_coordinates O a (s x) hx (u x)
  rw [orientation_chartFrameAt_eq] at h
  simpa only [Pi.mul_apply, Function.comp_def, a, c, e] using h

private theorem selected_lift_right_inverse : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : Completion.Surface d) (q : CompletionNormalQuotientTransport.CompletedNormalFiber d p),
      (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ
        (CompletionNormalQuotientLocalFactory.localLift d p p
          (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
            (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q)) = q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p q
  apply (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)).injective
  rw [CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ,
    CompletionNormalQuotientLocalFactory.localProjection_lift d p p
      (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)]

private theorem quotient_lift_difference_tangent : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : Completion.Surface d)
      (q : CompletionNormalQuotientTransport.CompletedNormalFiber d p)
      (n : TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
      (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ n = q →
      ∃ v : TangentSpace (𝓡 2) p,
        n - CompletionNormalQuotientLocalFactory.localLift d p p
          (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
            (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q) =
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p q n hn
  let P := CompletionNormalQuotientTransport.completedTangentImage d p
  let z := CompletionNormalQuotientLocalFactory.localLift d p p
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
      (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q)
  have hz : P.mkQ z = q := selected_lift_right_inverse d p q
  have hq : P.mkQ (n - z) = 0 := by rw [map_sub, hn, hz, sub_self]
  have hm : n - z ∈ P := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  change n - z ∈ LinearMap.range
    (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap at hm
  obtain ⟨v, hv⟩ := hm
  exact ⟨v, hv.symm⟩

private theorem rawNormalFrame_eq_localLift_mkQ : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (a p : Completion.Surface d) (hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (i : Fin 2), rawNormalFrame d a i p =
        (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ
          (CompletionNormalQuotientLocalFactory.localLift d a p (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a p hp i
  simp only [rawNormalFrame, dif_pos hp]
  symm
  apply (CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).injective
  rw [CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ,
    CompletionNormalQuotientLocalFactory.localProjection_lift d a p hp]
  exact ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp).apply_symm_apply _).symm

private theorem localLift_column_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (a : Completion.Surface d) (i : Fin 2),
      ContMDiffOn (𝓡 2) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
        (fun p => Bundle.TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
          (CompletionNormalQuotientLocalFactory.localLift d a p
            (EuclideanSpace.basisFun (Fin 2) ℝ i)))
        (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a i
  have h := (CompletionNormalQuotientLocalRegularity.localLift_ambient_smoothOn d a).comp
    ((contMDiff_id.prodMk contMDiff_const).contMDiffOn)
    (show MapsTo (fun p : Completion.Surface d => (p, EuclideanSpace.basisFun (Fin 2) ℝ i))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2))) from
      fun _ hp => ⟨hp, Set.mem_univ _⟩)
  convert h using 1
  funext x
  rfl

private theorem independent_tangent_normal {V Q : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Q] [Module ℝ Q] (q : V →ₗ[ℝ] Q) (u v : Fin 2 → V)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ (fun i => q (v i)))
    (hq : ∀ i, q (u i) = 0) : LinearIndependent ℝ ![u 0, u 1, v 0, v 1] := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro c hc i
  have hqv : c 2 • q (v 0) + c 3 • q (v 1) = 0 := by
    have h := congrArg q hc
    simpa [Fin.sum_univ_succ, hq] using h
  have hv' := hv ![c 2, c 3] (by simpa [Fin.sum_univ_succ] using hqv)
  have hc2 : c 2 = 0 := by simpa using hv' 0
  have hc3 : c 3 = 0 := by simpa using hv' 1
  have hu' := hu ![c 0, c 1] (by simpa [Fin.sum_univ_succ, hc2, hc3] using hc)
  have hc0 : c 0 = 0 := by simpa using hu' 0
  have hc1 : c 1 = 0 := by simpa using hu' 1
  fin_cases i <;> assumption

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:LIFT_BASIS_START:NOT_PASS"; e.flush

private theorem selected_ambient_topForm_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d,
      G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (surfaceTangentFrame d p 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (surfaceTangentFrame d p 1),
          CompletionNormalQuotientLocalFactory.localLift d p p (EuclideanSpace.basisFun (Fin 2) ℝ 0),
          CompletionNormalQuotientLocalFactory.localLift d p p (EuclideanSpace.basisFun (Fin 2) ℝ 1)] ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  let C := surfaceTangentCoordinates d p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  let D := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let L := CompletionNormalQuotientLocalFactory.localLift d p p
  let P := CompletionNormalQuotientTransport.completedTangentImage d p
  let q := P.mkQ
  let E := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
  let u := fun i : Fin 2 => D (b i)
  let v := fun i : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hu : LinearIndependent ℝ u := by
    simpa [u, Function.comp_def] using b.linearIndependent.map' D.toLinearMap
      (LinearMap.ker_eq_bot.mpr (G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p))
  have hv : LinearIndependent ℝ (fun i => q (v i)) := by
    have he : (fun i => E (q (v i))) = (fun i => EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      funext i
      simp only [E, q, P, v, L, CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ]
      exact CompletionNormalQuotientLocalFactory.localProjection_lift d p p
        (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) _
    have h : LinearIndependent ℝ (fun i : Fin 2 => EuclideanSpace.basisFun (Fin 2) ℝ i) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
    rw [← he] at h
    exact LinearIndependent.of_comp E.toLinearMap h
  have hq : ∀ i, q (u i) = 0 := by
    intro i
    change P.mkQ (D (b i)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b i, rfl⟩
  have hi := independent_tangent_normal q u v hu hv hq
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ (Model 4)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ 4).symm
  let b4 := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have hb4 := continuousTopForm_basis_ne_zero b4 (G.ambientOrientation.topForm (Completion.surfaceMap d p))
    (G.ambientOrientation.nonvanishing (Completion.surfaceMap d p))
  simpa [b4, u, v, D, L, b, C, surfaceTangentFrame, Module.Basis.coe_map, Function.comp_def] using hb4

private theorem normalAreaCoefficient_ne_zero : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ p : Completion.Surface d, normalAreaCoefficient d p ≠ 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p
  exact div_ne_zero (selected_ambient_topForm_ne_zero d p) (selected_surface_topForm_ne_zero d p)

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:COEFFICIENT_END:NOT_PASS"; e.flush

private theorem normalArea_selected_lifts_mul : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (p : Completion.Surface d) (t : Fin 2 → TangentSpace (𝓡 2) p)
      (q0 q1 : CompletionNormalQuotientTransport.CompletedNormalFiber d p),
      normalArea d p q0 q1 * G.surfaceOrientation.topForm p t =
        G.ambientOrientation.topForm (Completion.surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
            CompletionNormalQuotientLocalFactory.localLift d p p
              (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
                (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q0),
            CompletionNormalQuotientLocalFactory.localLift d p p
              (CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
                (CompletionNormalQuotientLocalFactory.localBaseSet_self d p) q1)] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p t q0 q1
  let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
  let L := CompletionNormalQuotientLocalFactory.localLift d p p
  let D := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let T := tangentContraction (G.ambientOrientation.topForm (Completion.surfaceMap d p)).toAlternatingMap
    (D (t 0)) (D (t 1))
  let F := T.compLinearMap L.toLinearMap
  have hdet := alternating_model_two F (C q0) (C q1)
  have hframe := coefficient_frame_identity d p t
  have hm0 : (fun i : Fin 2 => L (![C q0, C q1] i)) = ![L (C q0), L (C q1)] := by
    funext i
    fin_cases i <;> rfl
  have hmb : (fun i : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ![L (EuclideanSpace.basisFun (Fin 2) ℝ 0), L (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
    funext i
    fin_cases i <;> rfl
  simp only [F, AlternatingMap.compLinearMap_apply] at hdet
  change T (fun i : Fin 2 => L (![C q0, C q1] i)) =
    T (fun i : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) *
      ((C q0) 0 * (C q1) 1 - (C q0) 1 * (C q1) 0) at hdet
  rw [hm0, hmb] at hdet
  dsimp only [T] at hdet
  rw [tangentContraction_apply, tangentContraction_apply] at hdet
  simp [normalArea, C, D, L, G, EuclideanSpace.inner_eq_star_dotProduct] at *
  rw [hdet, ← hframe]
  ring

theorem normalArea_lift_formula :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (p : Completion.Surface d) (t : Fin 2 → TangentSpace (𝓡 2) p),
G.surfaceOrientation.topForm p t ≠ 0 →
∀ (q0 q1 : CompletionNormalQuotientTransport.CompletedNormalFiber d p)
  (n0 n1 : TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
(CompletionNormalQuotientTransport.completedTangentImage d p).mkQ n0 = q0 →
(CompletionNormalQuotientTransport.completedTangentImage d p).mkQ n1 = q1 →
normalArea d p q0 q1 =
 G.ambientOrientation.topForm (Completion.surfaceMap d p)
 ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
   mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1), n0, n1] /
 G.surfaceOrientation.topForm p t := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p t ht q0 q1 n0 n1 hn0 hn1
  let D := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
  let L := CompletionNormalQuotientLocalFactory.localLift d p p
  let omega := (G.ambientOrientation.topForm (Completion.surfaceMap d p)).toAlternatingMap
  have hi : LinearIndependent ℝ t := nonzero_surface_frame_independent d p t ht
  have hc : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) p) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ (Model 2)
    simpa [Model] using (@finrank_euclideanSpace_fin ℝ _ 2).symm
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hcoord (v : TangentSpace (𝓡 2) p) :
      D v = (b.repr v 0) • D (t 0) + (b.repr v 1) • D (t 1) := by
    have hv := b.sum_repr v
    have hv' : (b.repr v 0) • t 0 + (b.repr v 1) • t 1 = v := by
      simpa [b, Fin.sum_univ_succ] using hv
    calc
      D v = D ((b.repr v 0) • t 0 + (b.repr v 1) • t 1) := congrArg D hv'.symm
      _ = _ := by simp only [map_add, map_smul]
  obtain ⟨v0, hv0⟩ := quotient_lift_difference_tangent d p q0 n0 hn0
  obtain ⟨v1, hv1⟩ := quotient_lift_difference_tangent d p q1 n1 hn1
  have he0 : n0 = L (C q0) + ((b.repr v0 0) • D (t 0) + (b.repr v0 1) • D (t 1)) := by
    calc
      n0 = L (C q0) + (n0 - L (C q0)) := by abel
      _ = L (C q0) + D v0 := by rw [hv0]
      _ = _ := by rw [hcoord]
  have he1 : n1 = L (C q1) + ((b.repr v1 0) • D (t 0) + (b.repr v1 1) • D (t 1)) := by
    calc
      n1 = L (C q1) + (n1 - L (C q1)) := by abel
      _ = L (C q1) + D v1 := by rw [hv1]
      _ = _ := by rw [hcoord]
  have hrep : omega ![D (t 0), D (t 1), n0, n1] =
      omega ![D (t 0), D (t 1), L (C q0), L (C q1)] := by
    rw [he0, he1, ← tangentContraction_apply, tangentContraction_add_span,
      tangentContraction_add_span_right, tangentContraction_apply]
  apply (eq_div_iff ht).2
  exact (normalArea_selected_lifts_mul d p t q0 q1).trans hrep.symm

private theorem rawNormalFrame_area_lift_formula : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (a p : Completion.Surface d) (hp : p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (i j : Fin 2) (t : Fin 2 → TangentSpace (𝓡 2) p),
      G.surfaceOrientation.topForm p t ≠ 0 →
      normalArea d p (rawNormalFrame d a i p) (rawNormalFrame d a j p) =
      G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
          CompletionNormalQuotientLocalFactory.localLift d a p (EuclideanSpace.basisFun (Fin 2) ℝ i),
          CompletionNormalQuotientLocalFactory.localLift d a p (EuclideanSpace.basisFun (Fin 2) ℝ j)] /
      G.surfaceOrientation.topForm p t := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a p hp i j t ht
  apply normalArea_lift_formula d p t ht
  · exact (rawNormalFrame_eq_localLift_mkQ d a p hp i).symm
  · exact (rawNormalFrame_eq_localLift_mkQ d a p hp j).symm

theorem normalArea_alternating :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (p : Completion.Surface d) (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d p), normalArea d p u v = -normalArea d p v u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro p u v
  simp only [normalArea, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem normalArea_nondegenerate :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (p : Completion.Surface d) (u : CompletionNormalQuotientTransport.CompletedNormalFiber d p), (∀ v, normalArea d p u v = 0) → u = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p u h
  let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d p p
    (CompletionNormalQuotientLocalFactory.localBaseSet_self d p)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hn := normalAreaCoefficient_ne_zero d p
  have h0 := h (C.symm (b 1))
  have h1 := h (C.symm (b 0))
  have hc0 : C u 0 = 0 := by
    simp [normalArea, C, b, EuclideanSpace.inner_eq_star_dotProduct] at h0
    exact h0.resolve_left hn
  have hc1 : C u 1 = 0 := by
    simp [normalArea, C, b, EuclideanSpace.inner_eq_star_dotProduct] at h1
    exact h1.resolve_left hn
  apply C.injective
  ext i
  fin_cases i <;> simp_all

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:NONDEGENERATE_END:NOT_PASS"; e.flush

theorem rawNormalFrame_basis :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a p : Completion.Surface d), p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
LinearIndependent ℝ (fun i : Fin 2 => rawNormalFrame d a i p) ∧
Submodule.span ℝ (Set.range (fun i : Fin 2 => rawNormalFrame d a i p)) = ⊤ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a p hp
  let C := CompletionNormalQuotientLocalFactory.localFiberEquiv d a p hp
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map C.symm.toLinearEquiv
  have hb : (fun i : Fin 2 => rawNormalFrame d a i p) = b := by
    funext i
    simp [rawNormalFrame, hp, b, C]
  rw [hb]
  exact ⟨b.linearIndependent, b.span_eq⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:RAW_SMOOTH_START:NOT_PASS"; e.flush

theorem normalArea_raw_smooth :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a : Completion.Surface d) (i j : Fin 2),
ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
 (fun p => normalArea d p (rawNormalFrame d a i p) (rawNormalFrame d a j p))
 (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a i j p hp
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let t : ∀ x : Completion.Surface d, Fin 2 → TangentSpace (𝓡 2) x :=
    fun x k => localChartFrame (n := 2) p x k
  let D := fun x => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) x
  let L := fun x => CompletionNormalQuotientLocalFactory.localLift d a x
  let u := fun x => ![D x (t x 0), D x (t x 1),
    L x (EuclideanSpace.basisFun (Fin 2) ℝ i),
    L x (EuclideanSpace.basisFun (Fin 2) ℝ j)]
  have hsource : p ∈ (extChartAt (𝓡 2) p).source := mem_extChartAt_source p
  have htf (k : Fin 2) : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2)) ∞
      (fun x => Bundle.TotalSpace.mk' (Model 2) x (t x k)) p := by
    exact (localChartFrame_smoothOn p k).contMDiffAt
      ((isOpen_extChartAt_source (I := 𝓡 2) p).mem_nhds hsource)
  have hden := orientation_eval_total_smoothAt G.surfaceOrientation id p t contMDiffAt_id htf
  have hden0 : G.surfaceOrientation.topForm p (t p) ≠ 0 := by
    have h := orientation_chartFrameAt_ne_zero G.surfaceOrientation p p hsource
    simpa [t, localChartFrame, hsource] using h
  have hD := G.surfaceEmbedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have h0 := hD.contMDiffAt.comp p (htf 0)
  have h1 := hD.contMDiffAt.comp p (htf 1)
  have hL (k : Fin 2) := (localLift_column_smooth d a k).contMDiffAt
    ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hp)
  have hu (k : Fin 4) : ContMDiffAt (𝓡 2) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun x => Bundle.TotalSpace.mk' (Model 4) (Completion.surfaceMap d x) (u x k)) p := by
    fin_cases k
    · simpa [u, D, tangentMap, Function.comp_def] using h0
    · simpa [u, D, tangentMap, Function.comp_def] using h1
    · simpa [u, L] using hL i
    · simpa [u, L] using hL j
  have hnum := orientation_eval_total_smoothAt G.ambientOrientation
    (Completion.surfaceMap d) p u G.surfaceEmbedding.contMDiff.contMDiffAt hu
  have hratio := hnum.div₀ hden hden0
  have hU : ∀ᶠ x in 𝓝 p, x ∈ U :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hp
  have hchart : ∀ᶠ x in 𝓝 p, x ∈ (extChartAt (𝓡 2) p).source :=
    (isOpen_extChartAt_source (I := 𝓡 2) p).mem_nhds hsource
  have heq : (fun x => normalArea d x (rawNormalFrame d a i x) (rawNormalFrame d a j x)) =ᶠ[𝓝 p]
      (fun x => G.ambientOrientation.topForm (Completion.surfaceMap d x) (u x) /
        G.surfaceOrientation.topForm x (t x)) := by
    filter_upwards [hU, hchart] with x hxU hxc
    have hx0 : G.surfaceOrientation.topForm x (t x) ≠ 0 := by
      have he : t x = chartFrameAt p x hxc := by
        funext k
        dsimp only [t, localChartFrame]
        rw [dif_pos hxc]
      rw [he]
      exact orientation_chartFrameAt_ne_zero G.surfaceOrientation p x hxc
    simpa [U, D, L, u] using rawNormalFrame_area_lift_formula d a x hxU i j (t x) hx0
  exact (hratio.congr_of_eventuallyEq heq).contMDiffWithinAt

run_cmd do let e ← IO.getStderr; e.putStrLn "B164:NATIVE_POSITIVE_START:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionInducedNormalArea
