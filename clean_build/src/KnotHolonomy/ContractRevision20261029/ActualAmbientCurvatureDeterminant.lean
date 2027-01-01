import KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace

/-!
The actual physical ambient curvature preserves the ORIGINAL normalized
complex determinant. This is derived by differentiating the original native
SU2 determinant law twice and retaining the actual manifold Lie bracket.
Consequently the same actual rank-two curvature endomorphism is traceless;
no traceless-curvature premise or selected diagonal frame is added.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalCurvatureResidue

namespace KnotHolonomy.ContractRevision20261029.ActualAmbientCurvatureDeterminant
universe u

private theorem determinant_sub_right {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V [⋀^Fin 2]→L[ℂ] ℂ) (v x y : V) :
    a ![v, x-y] = a ![v,x] - a ![v,y] := by
  have hu (z : V) : Function.update ![v, (0 : V)] (1 : Fin 2) z = ![v,z] := by
    funext i
    fin_cases i <;> simp
  simpa only [hu] using a.map_update_sub ![v, (0 : V)] (1 : Fin 2) x y

/-- In actual complex dimension two, infinitesimal preservation of any
nonzero determinant forces the literal intrinsic endomorphism trace to vanish. -/
theorem trace_zero_of_determinant_preserving {V : Type u} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 2) ℂ V) (a : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (ha : a ≠ 0)
    (T : V →ₗ[ℂ] V) (hT : ∀ v w, a ![T v,w] + a ![v,T w] = 0) :
    LinearMap.trace ℂ V T = 0 := by
  have hnonzero : a b ≠ 0 := (a.map_basis_ne_zero_iff b).mpr ha
  have h := hT (b 0) (b 1)
  rw [a.eq_smul_basis_det b] at h
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_apply,
    Matrix.det_fin_two, Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Module.Basis.repr_self, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
    mul_one, mul_zero, zero_mul, sub_zero, zero_sub] at h
  apply (mul_eq_zero.mp (show a b * LinearMap.trace ℂ V T = 0 from ?_)).resolve_left hnonzero
  rw [LinearMap.trace_eq_matrix_trace ℂ b T]
  simpa [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply, mul_add] using h

variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- The actual Cartan curvature preserves the actual determinant, derived
from the original native first-derivative compatibility on all smooth tests. -/
theorem ambientCurvatureAction_determinant
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (s t : (y : Ambient d) → E.AmbientFiber y)
    (hs : SmoothAmbientSection E s) (ht : SmoothAmbientSection E t)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    E.bundle.determinant x ![ambientCurvatureAction E B X Y s x, t x] +
      E.bundle.determinant x ![s x, ambientCurvatureAction E B X Y t x] = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f : Ambient d → ℂ := fun y => E.bundle.determinant y ![s y,t y]
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f := E.bundle.determinant_smooth s t hs ht
  have hsX := covariantSection_smooth G E B hB s hs X hX
  have hsY := covariantSection_smooth G E B hB s hs Y hY
  have htX := covariantSection_smooth G E B hB t ht X hX
  have htY := covariantSection_smooth G E B hB t ht Y hY
  have hDX : (fun y => mvfderiv (𝓡 4) f y (X y)) =
      (fun y => E.bundle.determinant y ![B s y (X y),t y] +
        E.bundle.determinant y ![s y,B t y (X y)]) := by
    funext y
    exact hSU2.2.2 s t hs ht y (X y)
  have hDY : (fun y => mvfderiv (𝓡 4) f y (Y y)) =
      (fun y => E.bundle.determinant y ![B s y (Y y),t y] +
        E.bundle.determinant y ![s y,B t y (Y y)]) := by
    funext y
    exact hSU2.2.2 s t hs ht y (Y y)
  have hYs := (E.bundle.determinant_smooth (fun y => B s y (Y y)) t hsY ht).mdifferentiable (by simp) x
  have hYt := (E.bundle.determinant_smooth s (fun y => B t y (Y y)) hs htY).mdifferentiable (by simp) x
  have hXs := (E.bundle.determinant_smooth (fun y => B s y (X y)) t hsX ht).mdifferentiable (by simp) x
  have hXt := (E.bundle.determinant_smooth s (fun y => B t y (X y)) hs htX).mdifferentiable (by simp) x
  have hcomm := local_mvfderiv_apply_mlieBracket (𝓡 4) f Set.univ isOpen_univ
    (fun _ _ => hf.contMDiffAt) X Y hX hY x (mem_univ _)
  rw [hDX, hDY, mvfderiv_fun_add hYs hYt, mvfderiv_fun_add hXs hXt,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply] at hcomm
  erw [hSU2.2.2 s t hs ht x (_root_.VectorField.mlieBracket (𝓡 4) X Y x),
    hSU2.2.2 (fun y => B s y (Y y)) t hsY ht x (X x),
    hSU2.2.2 s (fun y => B t y (Y y)) hs htY x (X x),
    hSU2.2.2 (fun y => B s y (X y)) t hsX ht x (Y x),
    hSU2.2.2 s (fun y => B t y (X y)) hs htX x (Y x)] at hcomm
  simp only [ambientCurvatureAction, ContinuousAlternatingMap.map_vecCons_sub,
    determinant_sub_right]
  linear_combination -hcomm

private theorem exists_smoothAmbient_section_value (x : Ambient d) (v : E.AmbientFiber x) :
    ∃ s, SmoothAmbientSection E s ∧ s x = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨V, hV, hv⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) SU2Model v
  have hx : x ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨s, hs, hg⟩ := actualSmoothSection_globalGerm E.bundle (interior V) isOpen_interior
    x hx (FiberBundle.extend SU2Model v) (hv.mono interior_subset)
  refine ⟨s, hs, ?_⟩
  simpa only [FiberBundle.extend_apply_self] using hg.self_of_nhds

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Tracelessness of the SAME actual physical ambient curvature, for every
original tangent pair and fiber chart, with no additional curvature premise. -/
theorem physicalCurvature_trace_zero
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hxe : x ∈ e.baseSet)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    LinearMap.trace ℂ (E.AmbientFiber x)
      (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hxe v w).toLinearMap = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let T := actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hxe v w
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
    (ambientFiberCoordinates E x).toLinearEquiv.symm
  apply trace_zero_of_determinant_preserving b (E.bundle.determinant x).toAlternatingMap
  · intro hzero
    apply E.bundle.determinant_nonzero x
    ext u
    exact congrArg (fun a => a u) hzero
  · intro a c
    obtain ⟨s, hs, hsa⟩ := exists_smoothAmbient_section_value G E x a
    obtain ⟨t, ht, htc⟩ := exists_smoothAmbient_section_value G E x c
    let X := actualAmbientGlobalTangentExtension G x v
    let Y := actualAmbientGlobalTangentExtension G x w
    have hX := actualAmbientGlobalTangentExtension_smooth G x v
    have hY := actualAmbientGlobalTangentExtension_smooth G x w
    have h := ambientCurvatureAction_determinant G E B hB hSU2 s t hs ht X Y hX hY x
    rw [ambientCurvatureAction_eq_physical G E e B hB hSU2 Set.univ isOpen_univ s
      hs.contMDiffOn X Y hX hY x (mem_univ _) hxe,
      ambientCurvatureAction_eq_physical G E e B hB hSU2 Set.univ isOpen_univ t
      ht.contMDiffOn X Y hX hY x (mem_univ _) hxe] at h
    simp only [X, Y, actualAmbientGlobalTangentExtension_at, hsa, htc] at h
    change E.bundle.determinant x ![T a,c] + E.bundle.determinant x ![a,T c] = 0
    exact h

#print axioms trace_zero_of_determinant_preserving
#print axioms ambientCurvatureAction_determinant
#print axioms physicalCurvature_trace_zero
end KnotHolonomy.ContractRevision20261029.ActualAmbientCurvatureDeterminant
end
