import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage01Bundle
import Mathlib.LinearAlgebra.Trace

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula -/
section

/-!
The actual original native Cartan curvature equals the local coefficient
curvature of that same native connection. Local coefficient smoothness and
all differentiated section germs are supplied by the original native smooth
connection. The existing qualified general scalar Cartan and bilinear rules
cancel the second derivatives of the actual section coordinates.

The last theorem applies this equality to the ORIGINAL FiberBundle.extend
section and tangent inputs used by ambientCurvatureMatrix, using the actual
bump extensions and proved tangent tensoriality. No assigned curvature,
fiber-tensoriality assumption or replacement characteristic predicate is used.
Complex fiber linearity, invariant scalar regularity and compact 4D Stokes
remain subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent
open KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
local instance actualAmbientHomTopology :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Actual smooth coordinates of an actual locally smooth physical section.
The global germ is constructed, and the original coordinate supplier is reused. -/
theorem actualAmbientSectionCoordinates_smoothAt
    (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : (y : Ambient d) → E.AmbientFiber y)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) :
          TotalSpace SU2Model E.AmbientFiber)) U)
    (x : Ambient d) (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (chartCoordinates e σ) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨τ, hτ, hg⟩ := actualSmoothSection_globalGerm E.bundle U hU x hxU σ hσ
  have hcoords := (chartCoordinates_contMDiffOn (I := 𝓡 4) e τ hτ.contMDiffOn).contMDiffAt
    (e.open_baseSet.mem_nhds hxe)
  apply hcoords.congr_of_eventuallyEq
  filter_upwards [hg] with y hy
  exact congrArg (e.continuousLinearMapAt ℝ y) hy.symm

/-- The actual derivative/commutator of the native directional coefficients,
with the original Cartan order X,Y. -/
def actualAmbientDirectionalCurvature (B : AmbientConnection E)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y) (x : Ambient d) :
    SU2Model →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    mvfderiv (𝓡 4) (actualAmbientDirectionalPotential G E e B Y) x (X x) -
      mvfderiv (𝓡 4) (actualAmbientDirectionalPotential G E e B X) x (Y x) -
      actualAmbientDirectionalPotential G E e B (VectorField.mlieBracket (𝓡 4) X Y) x +
      (actualAmbientDirectionalPotential G E e B X x).comp
        (actualAmbientDirectionalPotential G E e B Y x) -
      (actualAmbientDirectionalPotential G E e B Y x).comp
        (actualAmbientDirectionalPotential G E e B X x)

/-- The original native curvature, evaluated on a genuine locally smooth
section, depends on precisely its actual physical value through this actual
local endomorphism. Every differential rule is applied on the true open set. -/
theorem actualAmbientCurvatureAction_chart_expression (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : (y : Ambient d) → E.AmbientFiber y)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) :
          TotalSpace SU2Model E.AmbientFiber)) U)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
    e.continuousLinearMapAt ℝ x (ambientCurvatureAction E B X Y σ x) =
      actualAmbientDirectionalCurvature G E e B X Y x (chartCoordinates e σ x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have hxO : x ∈ O := ⟨hxU, hxe⟩
  let f := chartCoordinates e σ
  let AX := actualAmbientDirectionalPotential G E e B X
  let AY := actualAmbientDirectionalPotential G E e B Y
  let Z := VectorField.mlieBracket (𝓡 4) X Y
  let AZ := actualAmbientDirectionalPotential G E e B Z
  have hf : ∀ y ∈ O, ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f y := by
    intro y hy
    exact actualAmbientSectionCoordinates_smoothAt G E e U hU σ hσ y hy.1 hy.2
  have hAX := actualAmbientDirectionalPotential_smoothAt G E e B hB X hX x hxe
  have hAY := actualAmbientDirectionalPotential_smoothAt G E e B hB Y hY x hxe
  have hD := actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU σ hσ
  have hBX : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (TotalSpace.mk' SU2Model y (B σ y (X y)) :
        TotalSpace SU2Model E.AmbientFiber)) U := hD.clm_bundle_apply hX.contMDiffOn
  have hBY : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (TotalSpace.mk' SU2Model y (B σ y (Y y)) :
        TotalSpace SU2Model E.AmbientFiber)) U := hD.clm_bundle_apply hY.contMDiffOn
  have hfirst (V : (y : Ambient d) → TangentSpace (𝓡 4) y) (y : Ambient d) (hy : y ∈ O) :
      chartCoordinates e (fun q => B σ q (V q)) y =
        mvfderiv (𝓡 4) f y (V y) +
          actualAmbientDirectionalPotential G E e B V y (f y) :=
    actualAmbientConnection_chart_expression G E e B σ y hy.2
      ((hσ.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)) (V y)
  have hgX : chartCoordinates e (fun y => B σ y (X y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 4) f y (X y) + AX y (f y)) := by
    filter_upwards [hO.mem_nhds hxO] with y hy
    exact hfirst X y hy
  have hgY : chartCoordinates e (fun y => B σ y (Y y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 4) f y (Y y) + AY y (f y)) := by
    filter_upwards [hO.mem_nhds hxO] with y hy
    exact hfirst Y y hy
  have hdfX := localDerivative_evaluation_smoothAt (𝓡 4) f X x (hf x hxO) (hX x)
  have hdfY := localDerivative_evaluation_smoothAt (𝓡 4) f Y x (hf x hxO) (hY x)
  have hAXf := hAX.clm_apply (hf x hxO)
  have hAYf := hAY.clm_apply (hf x hxO)
  have hprodY := local_mvfderiv_bilinear (𝓡 4)
    (ContinuousLinearMap.id ℝ (SU2Model →L[ℝ] SU2Model)) AY f x
    (hAY.mdifferentiableAt (by simp)) ((hf x hxO).mdifferentiableAt (by simp)) (X x)
  have hprodX := local_mvfderiv_bilinear (𝓡 4)
    (ContinuousLinearMap.id ℝ (SU2Model →L[ℝ] SU2Model)) AX f x
    (hAX.mdifferentiableAt (by simp)) ((hf x hxO).mdifferentiableAt (by simp)) (Y x)
  simp only [ContinuousLinearMap.id_apply] at hprodY hprodX
  have hsecondY :
      e.continuousLinearMapAt ℝ x (B (fun y => B σ y (Y y)) x (X x)) =
        mvfderiv (𝓡 4) (chartCoordinates e (fun y => B σ y (Y y))) x (X x) +
          AX x (chartCoordinates e (fun y => B σ y (Y y)) x) :=
    actualAmbientConnection_chart_expression G E e B (fun y => B σ y (Y y)) x hxe
      ((hBY.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) (X x)
  have hsecondX :
      e.continuousLinearMapAt ℝ x (B (fun y => B σ y (X y)) x (Y x)) =
        mvfderiv (𝓡 4) (chartCoordinates e (fun y => B σ y (X y))) x (Y x) +
          AY x (chartCoordinates e (fun y => B σ y (X y)) x) :=
    actualAmbientConnection_chart_expression G E e B (fun y => B σ y (X y)) x hxe
      ((hBX.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) (Y x)
  rw [actual_mvfderiv_congr hgY,
    mvfderiv_fun_add (hdfY.mdifferentiableAt (by simp)) (hAYf.mdifferentiableAt (by simp)),
    ContinuousLinearMap.add_apply, hprodY, hgY.self_of_nhds, map_add] at hsecondY
  rw [actual_mvfderiv_congr hgX,
    mvfderiv_fun_add (hdfX.mdifferentiableAt (by simp)) (hAXf.mdifferentiableAt (by simp)),
    ContinuousLinearMap.add_apply, hprodX, hgX.self_of_nhds, map_add] at hsecondX
  have hZ : e.continuousLinearMapAt ℝ x (B σ x (Z x)) =
      mvfderiv (𝓡 4) f x (Z x) + AZ x (f x) := hfirst Z x hxO
  have hcomm := local_mvfderiv_apply_mlieBracket (𝓡 4) f O hO hf X Y hX hY x hxO
  change mvfderiv (𝓡 4) f x (Z x) = _ at hcomm
  change e.continuousLinearMapAt ℝ x
      (B (fun y => B σ y (Y y)) x (X x) -
        B (fun y => B σ y (X y)) x (Y x) - B σ x (Z x)) = _
  rw [map_sub, map_sub, hsecondY, hsecondX, hZ, hcomm]
  change _ =
    (mvfderiv (𝓡 4) AY x (X x) - mvfderiv (𝓡 4) AX x (Y x) - AZ x +
      (AX x).comp (AY x) - (AY x).comp (AX x)) (f x)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- The same local endomorphism computes the ORIGINAL extension-based
curvature for every original physical value and pair of tangent vectors. -/
theorem actualAmbientOriginalCurvature_chart_expression (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (hxe : x ∈ e.baseSet) (s : E.AmbientFiber x)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    e.continuousLinearMapAt ℝ x
      (ambientCurvatureAction E B (FiberBundle.extend (Model 4) v)
        (FiberBundle.extend (Model 4) w) (FiberBundle.extend SU2Model s) x) =
      actualAmbientDirectionalCurvature G E e B
        (actualAmbientGlobalTangentExtension G x v)
        (actualAmbientGlobalTangentExtension G x w) x (e.continuousLinearMapAt ℝ x s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let X := actualAmbientGlobalTangentExtension G x v
  let Y := actualAmbientGlobalTangentExtension G x w
  have hX := actualAmbientGlobalTangentExtension_smooth G x v
  have hY := actualAmbientGlobalTangentExtension_smooth G x w
  have hvalue := actualAmbientCurvatureTangentTensor_on_fields G E B hB x s X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
  change actualAmbientCurvatureTangentTensor G E B hB x s
      (actualAmbientGlobalTangentExtension G x v x)
      (actualAmbientGlobalTangentExtension G x w x) = _ at hvalue
  rw [actualAmbientGlobalTangentExtension_at, actualAmbientGlobalTangentExtension_at,
    actualAmbientCurvatureTangentTensor_apply] at hvalue
  rw [hvalue]
  obtain ⟨V, hV, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) SU2Model s
  have hx : x ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  have h := actualAmbientCurvatureAction_chart_expression G E e B hB
    (interior V) isOpen_interior (FiberBundle.extend SU2Model s)
    (hs.mono interior_subset) X Y hX hY x hx hxe
  simpa only [chartCoordinates, FiberBundle.extend_apply_self] using h

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureLocalRegularity -/
section

/-!
Actual smoothness of the original native Cartan curvature. The original
smooth native connection differentiates each genuine local smooth section;
the same operation is applied twice, and the actual Lie bracket is smooth.
All section and tangent fields are allowed on the full genuine open set.

The coefficient version uses the already proved actual directional formula
in one fixed original fiber chart. No smoothness of any pointwise preferred
chart selector, curvature tensor, characteristic scalar or integrand is
assumed. Compact scalar integrability and four-dimensional Stokes remain
subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula
open KnotHolonomy.ContractRevision20261025.NativeNormalSurfaceCoreIntegrability

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureLocalRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

local instance actualAmbientHomTopology :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

/-- The literal original Cartan expression is locally smooth on every actual
open set carrying the given smooth section and tangent fields. -/
theorem actualAmbientCurvatureAction_smoothOn
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : (y : Ambient d) → E.AmbientFiber y)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) :
          TotalSpace SU2Model E.AmbientFiber)) U)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% X) U)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% Y) U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (TotalSpace.mk' SU2Model y (ambientCurvatureAction E B X Y σ y) :
        TotalSpace SU2Model E.AmbientFiber)) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hD := actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU σ hσ
  have hBX := hD.clm_bundle_apply hX
  have hBY := hD.clm_bundle_apply hY
  have hDBX := actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU
    (fun y => B σ y (X y)) hBX
  have hDBY := actualNativeLocalSectionDerivative_smooth E.bundle B hB U hU
    (fun y => B σ y (Y y)) hBY
  letI : IsManifold (𝓡 4) (∞ + 1) (Ambient d) := by
    simpa using G.ambientManifold
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (Ambient d) :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness])
  have hZ : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (T% (VectorField.mlieBracket (𝓡 4) X Y)) U := by
    intro y hy
    exact ((hX.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (hY.contMDiffAt (hU.mem_nhds hy)) (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)).contMDiffWithinAt
  exact ((hDBY.clm_bundle_apply hX).sub_section
    (hDBX.clm_bundle_apply hY)).sub_section (hD.clm_bundle_apply hZ)

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Coordinates of that same native curvature in a fixed actual chart are
smooth, without a claim about the diagonal preferred-coordinate choice. -/
theorem actualAmbientCurvatureAction_coordinates_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (σ : (y : Ambient d) → E.AmbientFiber y)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) :
          TotalSpace SU2Model E.AmbientFiber)) U)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% X) U)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% Y) U)
    (x : Ambient d) (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (chartCoordinates e (ambientCurvatureAction E B X Y σ)) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualAmbientSectionCoordinates_smoothAt G E e U hU
    (ambientCurvatureAction E B X Y σ)
    (actualAmbientCurvatureAction_smoothOn G E B hB U hU σ hσ X Y hX hY) x hxU hxe

/-- Smoothness of the actual derivative/commutator coefficient, derived from
the original native connection and the actual smooth tangent fields. -/
theorem actualAmbientDirectionalCurvature_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualAmbientDirectionalCurvature G E e B X Y) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hAX := actualAmbientDirectionalPotential_smoothAt G E e B hB X hX x hx
  have hAY := actualAmbientDirectionalPotential_smoothAt G E e B hB Y hY x hx
  letI : IsManifold (𝓡 4) (∞ + 1) (Ambient d) := by
    simpa using G.ambientManifold
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (Ambient d) :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness])
  have hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (T% (VectorField.mlieBracket (𝓡 4) X Y)) := by
    intro y
    exact (hX y).mlieBracket_vectorField (hY y) (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (by simp)
  have hAZ := actualAmbientDirectionalPotential_smoothAt G E e B hB
    (VectorField.mlieBracket (𝓡 4) X Y) hZ x hx
  have hDY := localDerivative_evaluation_smoothAt (𝓡 4)
    (actualAmbientDirectionalPotential G E e B Y) X x hAY (hX x)
  have hDX := localDerivative_evaluation_smoothAt (𝓡 4)
    (actualAmbientDirectionalPotential G E e B X) Y x hAX (hY x)
  exact (((hDY.sub hDX).sub hAZ).add (hAX.clm_comp hAY)).sub (hAY.clm_comp hAX)

theorem actualAmbientDirectionalCurvature_smoothOn
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualAmbientDirectionalCurvature G E e B X Y) e.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  exact (actualAmbientDirectionalCurvature_smoothAt G E e B hB X Y hX hY x hx).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureLocalRegularity
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalComplexPotential -/
section

/-!
Complex linearity of the actual local potential of ONE original native SU(2)
connection. The original chart need not be unitary: its constant frame is
complex linear, and the original connection's actual complex Leibniz rule is
applied to a supplied global smooth frame germ. Thus no SU(2) law for an
arbitrary chart-flat reference is assumed.

The final complex-linear map is literally the already constructed original
real potential, in the same chart and physical tangent direction. This gives
the local complex coefficient input for curvature; it asserts neither a
curvature value nor Chern--Weil, scalar integrability, or Stokes.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalComplexPotential

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The real and complex chart maps have the same actual point values. -/
theorem actualAmbientChart_real_complex (x : Ambient d) (hx : x ∈ e.baseSet)
    (w : E.AmbientFiber x) :
    e.continuousLinearMapAt ℝ x w = e.continuousLinearMapAt ℂ x w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx]

/-- The actual original complex Leibniz law makes the original chart
potential complex linear, using a genuine smooth section through its value. -/
theorem actualAmbientChartPotential_complex_smul (B : AmbientConnection E)
    (hB : AmbientSU2Condition E B) (x : Ambient d) (hx : x ∈ e.baseSet)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) (a : ℂ) (w : SU2Model) :
    actualAmbientChartPotential G E e B x (a • w) v =
      a • actualAmbientChartPotential G E e B x w v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨σ, hσ, hg⟩ := actualFrameSection_globalGerm E.bundle e x hx w
  have hσdiff := (hσ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hframe := ((actualFrameSection_smoothOn E.bundle e w).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have haframe := ((actualFrameSection_smoothOn E.bundle e (a • w)).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hga : ∀ᶠ y in 𝓝 x, a • σ y = e.symmL ℂ y (a • w) := by
    filter_upwards [hg] with y hy
    rw [hy, map_smul]
  have hadiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun y => (TotalSpace.mk' SU2Model y (a • σ y) :
        TotalSpace SU2Model E.AmbientFiber)) x := by
    apply haframe.congr_of_eventuallyEq
    filter_upwards [hga] with y hy
    exact congrArg (fun z : E.AmbientFiber y =>
      (TotalSpace.mk' SU2Model y z : TotalSpace SU2Model E.AmbientFiber)) hy
  have hσeq := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hσdiff hframe Filter.univ_mem hg
  have haeq := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hadiff haframe Filter.univ_mem hga
  have hc := hB.1 (fun _ => a) σ contMDiff_const hσ x v
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul, add_zero] at hc
  calc
    actualAmbientChartPotential G E e B x (a • w) v =
        e.continuousLinearMapAt ℝ x (B (fun y => e.symmL ℂ y (a • w)) x v) :=
      actualAmbientChartPotential_frame G E e B x hx (a • w) v
    _ = e.continuousLinearMapAt ℂ x (B (fun y => e.symmL ℂ y (a • w)) x v) :=
      actualAmbientChart_real_complex G E e x hx _
    _ = e.continuousLinearMapAt ℂ x (B (fun y => a • σ y) x v) := by rw [haeq]
    _ = e.continuousLinearMapAt ℂ x (a • B σ x v) := by rw [hc]
    _ = a • e.continuousLinearMapAt ℂ x (B σ x v) := map_smul _ _ _
    _ = a • e.continuousLinearMapAt ℝ x (B (fun y => e.symmL ℂ y w) x v) := by
      rw [hσeq, actualAmbientChart_real_complex G E e x hx]
    _ = a • actualAmbientChartPotential G E e B x w v := by
      rw [actualAmbientChartPotential_frame G E e B x hx w]

/-- The same actual potential with its proved complex-linear type. -/
def actualAmbientComplexPotential (B : AmbientConnection E)
    (hB : AmbientSU2Condition E B) (x : Ambient d) (hx : x ∈ e.baseSet)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) : SU2Model →L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine
    { toFun := fun w => actualAmbientChartPotential G E e B x w v
      map_add' := ?_
      map_smul' := ?_
      cont := ?_ }
  · intro w z
    simp only [map_add, ContinuousLinearMap.add_apply]
  · intro a w
    exact actualAmbientChartPotential_complex_smul G E e B hB x hx v a w
  · exact (continuous_eval_const v).comp (actualAmbientChartPotential G E e B x).continuous

theorem actualAmbientComplexPotential_apply (B : AmbientConnection E)
    (hB : AmbientSU2Condition E B) (x : Ambient d) (hx : x ∈ e.baseSet)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) (w : SU2Model) :
    actualAmbientComplexPotential G E e B hB x hx v w =
      actualAmbientChartPotential G E e B x w v := rfl

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalComplexPotential
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber -/
section

/-!
The actual ORIGINAL curvature is complex linear in its physical fiber input.
The actual local potential is complex linear by the original native SU(2)
Leibniz law. Differentiating that exact equality on the actual chart preserves
complex linearity, using the already qualified bilinear derivative rule.

The resulting complex-linear physical endomorphism is proved equal, on EVERY
physical vector, to the ORIGINAL extension-based ambientCurvatureAction. No
fiber tensoriality or curvature-matrix compatibility is assumed. This is a
pointwise fiber statement; scalar smoothness/integrability and 4D Stokes are
still separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalComplexPotential
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Differentiate the ACTUAL complex-linearity identity on the true chart.
The derivative is taken in a real physical tangent direction, as originally. -/
theorem actualAmbientDirectionalPotential_derivative_complex_smul
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (x : Ambient d) (hx : x ∈ e.baseSet) (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x)
    (a : ℂ) (s : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mvfderiv (𝓡 4) (actualAmbientDirectionalPotential G E e B X) x v) (a • s) =
      a • (mvfderiv (𝓡 4) (actualAmbientDirectionalPotential G E e B X) x v) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let A := actualAmbientDirectionalPotential G E e B X
  have hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) A x :=
    (actualAmbientDirectionalPotential_smoothAt G E e B hB X hX x hx).mdifferentiableAt (by simp)
  have heval (w : SU2Model) :
      mvfderiv (𝓡 4) (fun y => A y w) x v = (mvfderiv (𝓡 4) A x v) w := by
    have h := local_mvfderiv_bilinear (𝓡 4)
      (ContinuousLinearMap.id ℝ (SU2Model →L[ℝ] SU2Model)) A
      (fun _ : Ambient d => w) x hA mdifferentiableAt_const v
    simpa only [ContinuousLinearMap.id_apply, mvfderiv_const,
      ContinuousLinearMap.zero_apply, map_zero, zero_add] using h
  have hg : (fun y => A y (a • s)) =ᶠ[𝓝 x] (fun y => a • A y s) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact actualAmbientChartPotential_complex_smul G E e B hSU2 y hy (X y) a s
  have hmul := local_mvfderiv_bilinear (𝓡 4)
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] SU2Model →L[ℝ] SU2Model)
    (fun _ : Ambient d => a) (fun y => A y s) x mdifferentiableAt_const
    (hA.clm_apply mdifferentiableAt_const) v
  simp only [ContinuousLinearMap.lsmul_apply, mvfderiv_const,
    ContinuousLinearMap.zero_apply, zero_smul, add_zero] at hmul
  calc
    (mvfderiv (𝓡 4) A x v) (a • s) = mvfderiv (𝓡 4) (fun y => A y (a • s)) x v :=
      (heval (a • s)).symm
    _ = mvfderiv (𝓡 4) (fun y => a • A y s) x v :=
      congrArg (fun L : TangentSpace (𝓡 4) x →L[ℝ] SU2Model => L v) (actual_mvfderiv_congr hg)
    _ = a • mvfderiv (𝓡 4) (fun y => A y s) x v := hmul
    _ = a • (mvfderiv (𝓡 4) A x v) s := by rw [heval]

/-- Complex linearity of the actual derivative-and-commutator curvature. -/
theorem actualAmbientDirectionalCurvature_complex_smul
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) (a : ℂ) (s : SU2Model) :
    actualAmbientDirectionalCurvature G E e B X Y x (a • s) =
      a • actualAmbientDirectionalCurvature G E e B X Y x s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hA (V : (y : Ambient d) → TangentSpace (𝓡 4) y) (z : SU2Model) :
      actualAmbientDirectionalPotential G E e B V x (a • z) =
        a • actualAmbientDirectionalPotential G E e B V x z :=
    actualAmbientChartPotential_complex_smul G E e B hSU2 x hx (V x) a z
  simp only [actualAmbientDirectionalCurvature, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [actualAmbientDirectionalPotential_derivative_complex_smul G E e B hB hSU2 Y hY x hx,
    actualAmbientDirectionalPotential_derivative_complex_smul G E e B hB hSU2 X hX x hx]
  simp only [hA, smul_sub, smul_add]

/-- The same local curvature, with the complex-linear structure just proved. -/
def actualAmbientLocalCurvatureEndomorphism
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) : SU2Model →L[ℂ] SU2Model where
  toFun := actualAmbientDirectionalCurvature G E e B X Y x
  map_add' := (actualAmbientDirectionalCurvature G E e B X Y x).map_add
  map_smul' := actualAmbientDirectionalCurvature_complex_smul G E e B hB hSU2 X Y hX hY x hx
  cont := (actualAmbientDirectionalCurvature G E e B X Y x).continuous

theorem actualAmbientLocalCurvatureEndomorphism_apply
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) (s : SU2Model) :
    actualAmbientLocalCurvatureEndomorphism G E e B hB hSU2 X Y hX hY x hx s =
      actualAmbientDirectionalCurvature G E e B X Y x s := rfl

/-- Transport the actual local curvature through the SAME original chart.
The two smooth tangent fields are supplied from the actual point vectors. -/
def actualAmbientPhysicalCurvatureEndomorphism
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) : E.AmbientFiber x →L[ℂ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (e.continuousLinearEquivAt ℂ x hx).symm.toContinuousLinearMap.comp
      ((actualAmbientLocalCurvatureEndomorphism G E e B hB hSU2
        (actualAmbientGlobalTangentExtension G x v)
        (actualAmbientGlobalTangentExtension G x w)
        (actualAmbientGlobalTangentExtension_smooth G x v)
        (actualAmbientGlobalTangentExtension_smooth G x w) x hx).comp
        (e.continuousLinearEquivAt ℂ x hx).toContinuousLinearMap)

/-- Equality with the literal ORIGINAL action on every physical fiber value.
This proves the required pointwise fiber tensoriality rather than assuming it. -/
theorem actualAmbientPhysicalCurvatureEndomorphism_apply
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w s =
      ambientCurvatureAction E B (FiberBundle.extend (Model 4) v)
        (FiberBundle.extend (Model 4) w) (FiberBundle.extend SU2Model s) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have h := actualAmbientOriginalCurvature_chart_expression G E e B hB x hx s v w
  rw [actualAmbientChart_real_complex G E e x hx,
    actualAmbientChart_real_complex G E e x hx] at h
  apply (e.continuousLinearEquivAt ℂ x hx).injective
  simp only [actualAmbientPhysicalCurvatureEndomorphism, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    actualAmbientLocalCurvatureEndomorphism_apply]
  simpa only [Trivialization.coe_continuousLinearEquivAt_eq e hx] using h.symm

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace -/
section

/-!
The ORIGINAL ambient curvature matrices are the matrices of the actual
complex-linear physical curvature, in exactly ambientFiberCoordinates.
The existing trace-conjugation theorem then identifies each original trace
product with the same physical composition trace and with its expression in
ANY actual complex fiber coordinates. The literal original six-shuffle density
is consequently equal to its expression in a chosen original local chart.

No measurability of the arbitrary original coordinate choice is assumed, and
no new characteristic density is substituted for the original one. This is
the fiber-coordinate invariance step only. Actual local scalar smoothness,
compact KIntegrable, transgression and four-dimensional Stokes remain open.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology Matrix
open scoped Topology Manifold ContDiff Bundle Matrix BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace

private theorem conjugate_matrix_product_trace
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : V ≃ₗ[ℂ] SU2Model) (F H : V →ₗ[ℂ] V) :
    Matrix.trace
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (c.conj F) *
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (c.conj H)) =
      LinearMap.trace ℂ V (F.comp H) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  change Matrix.trace (LinearMap.toMatrix b b (c.conj F) *
    LinearMap.toMatrix b b (c.conj H)) = _
  rw [← LinearMap.toMatrix_comp b b b (c.conj F) (c.conj H),
    ← c.conj_comp H F, ← LinearMap.trace_eq_matrix_trace ℂ b]
  exact LinearMap.trace_conj' _ _

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The literal ORIGINAL matrix is the matrix of the SAME physical curvature,
conjugated by the ORIGINAL characteristic fiber-coordinate choice. -/
theorem actualAmbientCurvatureMatrix_toMatrix
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    ambientCurvatureMatrix E B x v w =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((ambientFiberCoordinates E x).toLinearEquiv.conj
          (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w).toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ambientFiberCoordinates E x
      (ambientCurvatureAction E B (FiberBundle.extend (Model 4) v)
        (FiberBundle.extend (Model 4) w)
        (FiberBundle.extend SU2Model
          ((ambientFiberCoordinates E x).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) x) i =
    ambientFiberCoordinates E x
      (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w
        ((ambientFiberCoordinates E x).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i
  rw [actualAmbientPhysicalCurvatureEndomorphism_apply]

/-- Each ORIGINAL trace product is the trace of the actual physical
composition, in the original order (v,w) followed by (a,b). -/
theorem actualAmbientCurvatureMatrix_trace_physical
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (v w a b : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    Matrix.trace (ambientCurvatureMatrix E B x v w * ambientCurvatureMatrix E B x a b) =
      LinearMap.trace ℂ (E.AmbientFiber x)
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w).toLinearMap.comp
          (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx a b).toLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualAmbientCurvatureMatrix_toMatrix G E e B hB hSU2 x hx v w,
    actualAmbientCurvatureMatrix_toMatrix G E e B hB hSU2 x hx a b]
  exact conjugate_matrix_product_trace (ambientFiberCoordinates E x).toLinearEquiv _ _

/-- A chosen fiber-coordinate expression equals the ORIGINAL trace, for any
complex-linear coordinate isomorphism of the same actual fiber. In particular
the original chart e can be used; its smoothness will be used separately. -/
theorem actualAmbientCurvatureMatrix_trace_chart
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (v w a b : letI := G.ambientCharts; TangentSpace (𝓡 4) x)
    (c : E.AmbientFiber x ≃L[ℂ] SU2Model) :
    Matrix.trace (ambientCurvatureMatrix E B x v w * ambientCurvatureMatrix E B x a b) =
      Matrix.trace
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (c.toLinearEquiv.conj
              (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w).toLinearMap) *
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
            (c.toLinearEquiv.conj
              (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx a b).toLinearMap)) := by
  exact (actualAmbientCurvatureMatrix_trace_physical G E e B hB hSU2 x hx v w a b).trans
    (conjugate_matrix_product_trace c.toLinearEquiv _ _).symm

/-- Apply that exact equality to the ORIGINAL six shuffle terms and the
ORIGINAL compact tangent basis and volume denominator. No sign, measure,
ambient inclusion, or coordinate order is changed. -/
theorem actualAmbientC2Density_fiber_chart
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (q : GlobalBlowup d) (hq : ambientCore d q ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let x := ambientCore d q
    let v := fun i : Fin 4 => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q (compactBasis q i)
    let c := e.continuousLinearEquivAt ℂ x hq
    let F := fun i j =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (c.toLinearEquiv.conj
          (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hq (v i) (v j)).toLinearMap)
    ambientC2Density E B q =
      (∑ k : Fin 6, Matrix.trace (F (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
        F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))).re /
        (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let x := ambientCore d q
  let v := fun i : Fin 4 => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q (compactBasis q i)
  let c := e.continuousLinearEquivAt ℂ x hq
  let F := fun i j =>
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (c.toLinearEquiv.conj
        (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hq (v i) (v j)).toLinearMap)
  change
    (∑ k : Fin 6, Matrix.trace
      (ambientCurvatureMatrix E B x (v (ASDGeometry.pairFirst k)) (v (ASDGeometry.pairSecond k)) *
        ambientCurvatureMatrix E B x
          (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))
          (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))).re /
      (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q)) =
    (∑ k : Fin 6, Matrix.trace (F (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) *
      F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))).re /
      (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q))
  apply congrArg (fun z : ℂ => z.re /
    (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q)))
  apply Finset.sum_congr rfl
  intro k hk
  exact actualAmbientCurvatureMatrix_trace_chart G E e B hB hSU2 x hq
    (v (ASDGeometry.pairFirst k)) (v (ASDGeometry.pairSecond k))
    (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))
    (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))) c

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace
end
end
