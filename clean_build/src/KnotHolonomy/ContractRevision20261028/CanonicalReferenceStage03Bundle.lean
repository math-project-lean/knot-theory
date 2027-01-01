import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage02Bundle
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.LocallyCompact

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity -/
section

/-!
The original curvature product trace, evaluated on actual smooth tangent
fields, is smooth. The actual original native curvature is first identified
with its already proved smooth fixed-chart directional coefficient. Trace
invariance removes the original independently chosen fiber coordinates.
The original physical connection, tangent values and matrix product order
are unchanged. No regularity of a diagonal preferred chart selector is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology Matrix
open scoped Topology Manifold ContDiff Bundle Matrix BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalComplexPotential
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalCurvatureFormula
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureLocalRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity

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

/-- The original physical curvature, on the values of actual smooth fields,
equals the same fixed-chart coefficient. Tangent tensoriality is supplied. -/
theorem actualAmbientPhysicalCurvature_fields_chart
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) (s : E.AmbientFiber x) :
    e.continuousLinearMapAt ℝ x
      (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx (X x) (Y x) s) =
      actualAmbientDirectionalCurvature G E e B X Y x (e.continuousLinearMapAt ℝ x s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualAmbientPhysicalCurvatureEndomorphism_apply]
  have ht := actualAmbientCurvatureTangentTensor_on_fields G E B hB x s X Y
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  rw [actualAmbientCurvatureTangentTensor_apply] at ht
  rw [ht]
  obtain ⟨V, hV, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) SU2Model s
  have hxV : x ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  have h := actualAmbientCurvatureAction_chart_expression G E e B hB
    (interior V) isOpen_interior (FiberBundle.extend SU2Model s)
    (hs.mono interior_subset) X Y hX hY x hxV hx
  simpa only [chartCoordinates, FiberBundle.extend_apply_self] using h

def actualAmbientDirectionalCurvatureMatrix (B : AmbientConnection E)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (x : Ambient d) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => actualAmbientDirectionalCurvature G E e B X Y x
    (EuclideanSpace.basisFun (Fin 2) ℂ j) i

/-- Its entries are actual smooth coefficients in this one original chart. -/
theorem actualAmbientDirectionalCurvatureMatrix_entry_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => actualAmbientDirectionalCurvatureMatrix G E e B X Y y i j) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := (actualAmbientDirectionalCurvature_smoothAt G E e B hB X Y hX hY x hx).clm_apply
    (contMDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℂ j))
  exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).restrictScalars ℝ).contMDiff.contMDiffAt.comp x h

/-- Actual conjugation of the physical curvature gives this same matrix,
not a newly assigned local curvature. -/
theorem actualAmbientPhysicalCurvature_toMatrix_fields
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (x : Ambient d) (hx : x ∈ e.baseSet) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((e.continuousLinearEquivAt ℂ x hx).toLinearEquiv.conj
          (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx (X x) (Y x)).toLinearMap) =
      actualAmbientDirectionalCurvatureMatrix G E e B X Y x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (e.continuousLinearEquivAt ℂ x hx)
      (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx (X x) (Y x)
        ((e.continuousLinearEquivAt ℂ x hx).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i = _
  have h := actualAmbientPhysicalCurvature_fields_chart G E e B hB hSU2 X Y hX hY x hx
    ((e.continuousLinearEquivAt ℂ x hx).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))
  rw [actualAmbientChart_real_complex G E e x hx,
    actualAmbientChart_real_complex G E e x hx] at h
  have hc : e.continuousLinearMapAt ℂ x
      ((e.continuousLinearEquivAt ℂ x hx).symm (EuclideanSpace.basisFun (Fin 2) ℂ j)) =
      EuclideanSpace.basisFun (Fin 2) ℂ j := by
    simpa only [Trivialization.coe_continuousLinearEquivAt_eq e hx] using
      (e.continuousLinearEquivAt ℂ x hx).apply_symm_apply (EuclideanSpace.basisFun (Fin 2) ℂ j)
  rw [hc] at h
  have heval := congrArg (fun w : SU2Model => w i) h
  simpa only [Trivialization.coe_continuousLinearEquivAt_eq e hx,
    ContinuousLinearEquiv.apply_symm_apply, actualAmbientDirectionalCurvatureMatrix] using heval

/-- The SAME original trace product equals the smooth fixed-chart one. -/
theorem actualAmbientCurvatureMatrix_trace_fields_chart
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y Z T : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Z))
    (hT : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% T))
    (x : Ambient d) (hx : x ∈ e.baseSet) :
    Matrix.trace (ambientCurvatureMatrix E B x (X x) (Y x) *
      ambientCurvatureMatrix E B x (Z x) (T x)) =
      Matrix.trace (actualAmbientDirectionalCurvatureMatrix G E e B X Y x *
        actualAmbientDirectionalCurvatureMatrix G E e B Z T x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := actualAmbientCurvatureMatrix_trace_chart G E e B hB hSU2 x hx
    (X x) (Y x) (Z x) (T x) (e.continuousLinearEquivAt ℂ x hx)
  rw [actualAmbientPhysicalCurvature_toMatrix_fields G E e B hB hSU2 X Y hX hY x hx,
    actualAmbientPhysicalCurvature_toMatrix_fields G E e B hB hSU2 Z T hZ hT x hx] at h
  exact h

/-- Smoothness of the literal original product trace. The fixed-chart
formula holds on a genuine open neighborhood, so it supplies the scalar
regularity without asserting regularity of the preferred matrix choice. -/
theorem actualAmbientCurvatureMatrix_trace_fields_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (X Y Z T : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y))
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Z))
    (hT : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% T))
    (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => Matrix.trace (ambientCurvatureMatrix E B y (X y) (Y y) *
        ambientCurvatureMatrix E B y (Z y) (T y))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => Matrix.trace (actualAmbientDirectionalCurvatureMatrix G E e B X Y y *
        actualAmbientDirectionalCurvatureMatrix G E e B Z T y)) x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply ContMDiffAt.sum
    intro i hi
    apply ContMDiffAt.sum
    intro j hj
    have hA := actualAmbientDirectionalCurvatureMatrix_entry_smoothAt G E e B hB X Y hX hY x hx i j
    have hH := actualAmbientDirectionalCurvatureMatrix_entry_smoothAt G E e B hB Z T hZ hT x hx j i
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hA).clm_apply hH
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact actualAmbientCurvatureMatrix_trace_fields_chart G E e B hB hSU2 X Y Z T hX hY hZ hT y hy

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalTangentTrace -/
section

/-!
Local tangent fields are extended by actual ambient bumps, so the already
proved original trace regularity on global fields applies to every genuine
local tangent frame. No smoothness of a preferred pointwise selector is
asserted. The same original connection and trace product are retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology Matrix
open scoped Topology Manifold ContDiff Bundle Matrix BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTraceRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalTangentTrace

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

/-- A genuine local smooth tangent field has a global smooth germ, constructed
by a bump supported in its actual open domain. -/
theorem actualAmbientLocalTangentField_globalGerm
    (U : Set (Ambient d)) (hU : IsOpen U)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% X) U)
    (x : Ambient d) (hx : x ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ Y : (y : Ambient d) → TangentSpace (𝓡 4) y,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% Y) ∧ Y =ᶠ[𝓝 x] X := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hd : Disjoint Uᶜ ({x} : Set (Ambient d)) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Ambient d → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 y] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  refine ⟨fun y => b y • X y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp hX, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

variable (E : FramedSU2Bundle.{u} d G)
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts; Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Original product trace regularity on arbitrary actual local smooth
tangent fields. Its local-to-global inputs are supplied by the actual bumps. -/
theorem actualAmbientCurvatureMatrix_trace_localFields_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (X Y Z T : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% X) U)
    (hY : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% Y) U)
    (hZ : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% Z) U)
    (hT : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (T% T) U)
    (x : Ambient d) (hx : x ∈ U) (hxe : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => Matrix.trace (ambientCurvatureMatrix E B y (X y) (Y y) *
        ambientCurvatureMatrix E B y (Z y) (T y))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨X', hX', hgX⟩ := actualAmbientLocalTangentField_globalGerm G U hU X hX x hx
  obtain ⟨Y', hY', hgY⟩ := actualAmbientLocalTangentField_globalGerm G U hU Y hY x hx
  obtain ⟨Z', hZ', hgZ⟩ := actualAmbientLocalTangentField_globalGerm G U hU Z hZ x hx
  obtain ⟨T', hT', hgT⟩ := actualAmbientLocalTangentField_globalGerm G U hU T hT x hx
  apply (actualAmbientCurvatureMatrix_trace_fields_smoothAt G E e B hB hSU2
    X' Y' Z' T' hX' hY' hZ' hT' x hxe).congr_of_eventuallyEq
  filter_upwards [hgX, hgY, hgZ, hgT] with y ha hb hc hd
  rw [ha, hb, hc, hd]

variable (τ : letI := G.ambientCharts; letI := G.ambientManifold;
  Trivialization (Model 4)
    (TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d))
variable [hτ : letI := G.ambientCharts; letI := G.ambientManifold;
  MemTrivializationAtlas τ]

/-- The actual original tangent frame on its full original chart domain. -/
theorem actualAmbientTangentFrame_smoothOn (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (TotalSpace.mk' (Model 4) y (τ.symmL ℝ y v) :
        TangentBundle (𝓡 4) (Ambient d))) τ.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := (τ.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := v)))
    (fun y hy => τ.mem_target.mpr hy)
  apply h.congr
  intro y hy
  rw [τ.symmL_apply hy]
  exact τ.mk_symm hy v

theorem actualAmbientCurvatureMatrix_trace_tangentChart_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (v w a b : Model 4) (x : Ambient d) (hxe : x ∈ e.baseSet)
    (hxτ : letI := G.ambientCharts; letI := G.ambientManifold; x ∈ τ.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => Matrix.trace
        (ambientCurvatureMatrix E B y (τ.symmL ℝ y v) (τ.symmL ℝ y w) *
          ambientCurvatureMatrix E B y (τ.symmL ℝ y a) (τ.symmL ℝ y b))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualAmbientCurvatureMatrix_trace_localFields_smoothAt G E e B hB hSU2
    τ.baseSet τ.open_baseSet
    (fun y => τ.symmL ℝ y v) (fun y => τ.symmL ℝ y w)
    (fun y => τ.symmL ℝ y a) (fun y => τ.symmL ℝ y b)
    (actualAmbientTangentFrame_smoothOn G τ v)
    (actualAmbientTangentFrame_smoothOn G τ w)
    (actualAmbientTangentFrame_smoothOn G τ a)
    (actualAmbientTangentFrame_smoothOn G τ b) x hxτ hxe

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalTangentTrace
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm -/
section

/-!
Package the ORIGINAL native curvature entries, with their proved tangent
bilinearity and self-zero law, as actual two-covectors. The existing actual
six-signed-shuffle RealTwoFormWedge constructs the real trace four-covector.
Its evaluation is proved to be the literal original six-shuffle expression,
including the original pair 31 and both negative 13 terms.

Pull back by the ORIGINAL ambientCore derivative and use the ORIGINAL
nonzero reference four-volume. The resulting intrinsic ratio is exactly
ambientC2Density, and its expression is independent of the tangent frame.
No scalar measurability, KIntegrable, transgression, or four-dimensional
Stokes conclusion is asserted here.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm

/-- A self-zero continuous bilinear map gives its actual two-covector.
The normed hypothesis is used only for joint continuity, not for its value. -/
private def bilinearTwoForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ v, A v v = 0) : V [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    { toMultilinearMap := MultilinearMap.mk' (fun v => A (v 0) (v 1))
        (by
          intro v i a b
          fin_cases i <;>
            simp [Function.update, map_add, ContinuousLinearMap.add_apply])
        (by
          intro v i r a
          fin_cases i <;>
            simp [Function.update, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])
      cont := (A.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1) }
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v (0 : Fin 2) = v 1 at hij
      change A (v 0) (v 1) = 0
      rw [hij, hA]
    · change v (1 : Fin 2) = v 0 at hij
      change A (v 0) (v 1) = 0
      rw [hij, hA]
    · exact (hne rfl).elim

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The actual real component of an ORIGINAL curvature matrix entry.
The local model norm below realizes the already fixed tangent topology solely
for joint continuity; it assigns no new physical metric or connection. -/
def actualAmbientCurvatureEntryTwoForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (part : ℂ →L[ℝ] ℝ) (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (TangentSpace (𝓡 4) x) [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  let P : E.AmbientFiber x →L[ℝ] ℝ := part.comp
    (((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) i).comp
      (ambientFiberCoordinates E x).toContinuousLinearMap).restrictScalars ℝ)
  let s := (ambientFiberCoordinates E x).symm (EuclideanSpace.basisFun (Fin 2) ℂ j)
  let A := (ContinuousLinearMap.postcomp (TangentSpace (𝓡 4) x) P).comp
    (actualAmbientCurvatureTangentTensor G E B hB x s)
  refine bilinearTwoForm A ?_
  intro v
  change P (actualAmbientCurvatureTangentTensor G E B hB x s v v) = 0
  rw [actualAmbientCurvatureTangentTensor_self, map_zero]

/-- Its values are the literal original matrix entries, not a new curvature. -/
theorem actualAmbientCurvatureEntryTwoForm_apply
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (part : ℂ →L[ℝ] ℝ) (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v w : TangentSpace (𝓡 4) x,
      actualAmbientCurvatureEntryTwoForm G E B hB x part i j ![v,w] =
        part (ambientCurvatureMatrix E B x v w i j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v w
  rfl

/-- Original Cartan order gives the original matrix antisymmetry. -/
theorem actualAmbientCurvatureMatrix_swap (B : AmbientConnection E) (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v w : TangentSpace (𝓡 4) x,
      ambientCurvatureMatrix E B x w v = -ambientCurvatureMatrix E B x v w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v w
  ext i j
  unfold ambientCurvatureMatrix
  rw [actualAmbientCurvatureAction_swap G E B]
  simp only [map_neg, PiLp.neg_apply, Matrix.neg_apply]

/-- Actual trace of curvature wedge curvature, using the existing six-shuffle
wedge of real two-covectors. Both real and imaginary parts are retained. -/
def actualAmbientCurvatureFourForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (TangentSpace (𝓡 4) x) [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∑ i : Fin 2, ∑ j : Fin 2,
    (realTwoFormWedge
        (actualAmbientCurvatureEntryTwoForm G E B hB x Complex.reCLM i j)
        (actualAmbientCurvatureEntryTwoForm G E B hB x Complex.reCLM j i) -
      realTwoFormWedge
        (actualAmbientCurvatureEntryTwoForm G E B hB x Complex.imCLM i j)
        (actualAmbientCurvatureEntryTwoForm G E B hB x Complex.imCLM j i))

/-- The actual four-covector evaluates to EXACTLY the original six terms.
The two appearances of pair31 are changed by the proved original swap law. -/
theorem actualAmbientCurvatureFourForm_apply
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : Fin 4 → TangentSpace (𝓡 4) x,
      actualAmbientCurvatureFourForm G E B hB x v =
        (∑ k : Fin 6, Matrix.trace
          (ambientCurvatureMatrix E B x (v (ASDGeometry.pairFirst k))
              (v (ASDGeometry.pairSecond k)) *
            ambientCurvatureMatrix E B x (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))
              (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))).re := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  simp only [actualAmbientCurvatureFourForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.sub_apply, realTwoFormWedge_apply,
    actualAmbientCurvatureEntryTwoForm_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  have h31 := actualAmbientCurvatureMatrix_swap G E B x (v 1) (v 3)
  simp [Fin.sum_univ_succ, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
    ASDGeometry.complementaryPair, h31, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Complex.mul_re] <;> ring

/-- Pullback along the ORIGINAL compact inclusion, with the original 1/(8π²)
coefficient. The target is the original compact tangent space. -/
def actualAmbientCompactC2FourForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q : GlobalBlowup d) : (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (8 * Real.pi ^ 2)⁻¹ •
    (actualAmbientCurvatureFourForm G E B hB (ambientCore d q)).compContinuousLinearMap
      (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q)

/-- The unchanged original scalar is the actual four-form/volume ratio. -/
theorem actualAmbientC2Density_eq_ratio
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q : GlobalBlowup d) :
    ambientC2Density E B q =
      globalBlowupFourFormRatio d q (actualAmbientCompactC2FourForm G E B hB q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hb : (globalBlowupTangentFourBasis d q :
      Fin 4 → TangentSpace (𝓡∂ 4) q) = compactBasis q := by
    funext i
    rfl
  rw [globalBlowupFourFormRatio, hb]
  simp only [actualAmbientCompactC2FourForm, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul,
    actualAmbientCurvatureFourForm_apply, Function.comp_apply]
  let v := fun i : Fin 4 =>
    mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q (compactBasis q i)
  let n : ℝ := (∑ k : Fin 6, Matrix.trace
    (ambientCurvatureMatrix E B (ambientCore d q)
        (v (ASDGeometry.pairFirst k)) (v (ASDGeometry.pairSecond k)) *
      ambientCurvatureMatrix E B (ambientCore d q)
        (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))
        (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))).re
  change n / (8 * Real.pi ^ 2 * globalReferenceFourVolume d q (compactBasis q)) =
    (8 * Real.pi ^ 2)⁻¹ * n / globalReferenceFourVolume d q (compactBasis q)
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Any original compact tangent frame with nonzero original volume computes
that same ORIGINAL density. No preferred tangent-coordinate measurability is
needed for this algebraic equality. -/
theorem actualAmbientC2Density_any_frame
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q : GlobalBlowup d) (v : Fin 4 → TangentSpace (𝓡∂ 4) q)
    (hv : globalReferenceFourVolume d q v ≠ 0) :
    ambientC2Density E B q =
      actualAmbientCompactC2FourForm G E B hB q v / globalReferenceFourVolume d q v := by
  rw [actualAmbientC2Density_eq_ratio]
  exact (globalBlowupFourFormRatio_any_frame d q
    (actualAmbientCompactC2FourForm G E B hB q) v hv).symm

/-- The original compact four-covector is the original density times the
original reference volume, using the established intrinsic ratio theorem. -/
theorem actualAmbientCompactC2FourForm_eq_density_volume
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q : GlobalBlowup d) :
    actualAmbientCompactC2FourForm G E B hB q =
      ambientC2Density E B q • globalReferenceFourVolume d q := by
  rw [actualAmbientC2Density_eq_ratio]
  exact globalBlowupFourFormRatio_smul d q (actualAmbientCompactC2FourForm G E B hB q)

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualAmbientFourFormCoordinates -/
section

/-!
The actual original curvature four-form has smooth coefficients in every
actual original tangent chart. The local trace regularity supplies its one
top-degree coefficient, and finite-dimensional alternating algebra supplies
the whole form. Neither an assigned smooth curvature nor a regular preferred
diagonal frame is assumed. Pullback and the original volume ratio follow
as subsequent steps on the same objects.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalTangentTrace
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientFourFormCoordinates

private theorem actualModelFourForm_eq_coefficient_volume
    (α : (Model 4) [⋀^Fin 4]→L[ℝ] ℝ) :
    α = α (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis • physicalFourVolume := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hα := α.toAlternatingMap.eq_smul_basis_det b
  have hω := physicalFourVolume.toAlternatingMap.eq_smul_basis_det b
  change physicalFourVolume.toAlternatingMap = physicalFourVolume b • b.det at hω
  rw [physicalFourVolume_basis, one_smul] at hω
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change α.toAlternatingMap = α b • physicalFourVolume.toAlternatingMap
  rw [hω]
  exact hα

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
variable (τ : letI := G.ambientCharts; letI := G.ambientManifold;
  Trivialization (Model 4)
    (TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d))
variable [hτ : letI := G.ambientCharts; letI := G.ambientManifold;
  MemTrivializationAtlas τ]

/-- The SAME actual original four-form in an actual tangent chart. -/
def actualAmbientCurvatureCoordinateFourForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) : (Model 4) [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualAmbientCurvatureFourForm G E B hB x).compContinuousLinearMap (τ.symmL ℝ x)

theorem actualAmbientCurvatureCoordinateFourForm_apply
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (v : Fin 4 → Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualAmbientCurvatureCoordinateFourForm G E τ B hB x v =
      (∑ k : Fin 6, Matrix.trace
        (ambientCurvatureMatrix E B x
            (τ.symmL ℝ x (v (ASDGeometry.pairFirst k)))
            (τ.symmL ℝ x (v (ASDGeometry.pairSecond k))) *
          ambientCurvatureMatrix E B x
            (τ.symmL ℝ x (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))))
            (τ.symmL ℝ x (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))))).re := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact actualAmbientCurvatureFourForm_apply G E B hB x (fun i => τ.symmL ℝ x (v i))

/-- Every fixed-vector coefficient is genuinely smooth on the whole original
overlap, with all six original signs and terms retained. -/
theorem actualAmbientCurvatureCoordinateFourForm_eval_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (v : Fin 4 → Model 4) (x : Ambient d) (hxe : x ∈ e.baseSet)
    (hxτ : letI := G.ambientCharts; letI := G.ambientManifold; x ∈ τ.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun y => actualAmbientCurvatureCoordinateFourForm G E τ B hB y v) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => ∑ k : Fin 6, Matrix.trace
        (ambientCurvatureMatrix E B y
            (τ.symmL ℝ y (v (ASDGeometry.pairFirst k)))
            (τ.symmL ℝ y (v (ASDGeometry.pairSecond k))) *
          ambientCurvatureMatrix E B y
            (τ.symmL ℝ y (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))))
            (τ.symmL ℝ y (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))))) x := by
    apply ContMDiffAt.sum
    intro k hk
    exact actualAmbientCurvatureMatrix_trace_tangentChart_smoothAt G E e τ B hB hSU2
      (v (ASDGeometry.pairFirst k)) (v (ASDGeometry.pairSecond k))
      (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))
      (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))) x hxe hxτ
  apply (Complex.reCLM.contMDiff.contMDiffAt.comp x h).congr_of_eventuallyEq
  filter_upwards [] with y
  exact actualAmbientCurvatureCoordinateFourForm_apply G E τ B hB y v

/-- The actual original coordinate four-form itself, not only its individual
numeric evaluations, is C-infinity in the finite-dimensional model space. -/
theorem actualAmbientCurvatureCoordinateFourForm_smoothAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hxe : x ∈ e.baseSet)
    (hxτ : letI := G.ambientCharts; letI := G.ambientManifold; x ∈ τ.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, (Model 4) [⋀^Fin 4]→L[ℝ] ℝ) ∞
      (actualAmbientCurvatureCoordinateFourForm G E τ B hB) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hc := actualAmbientCurvatureCoordinateFourForm_eval_smoothAt G E e τ B hB hSU2
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis x hxe hxτ
  have hs := (ContinuousLinearMap.toSpanSingleton ℝ physicalFourVolume).contMDiff.contMDiffAt.comp x hc
  apply hs.congr_of_eventuallyEq
  filter_upwards [] with y
  exact actualModelFourForm_eq_coefficient_volume (actualAmbientCurvatureCoordinateFourForm G E τ B hB y)

theorem actualAmbientCurvatureCoordinateFourForm_smoothOn
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, (Model 4) [⋀^Fin 4]→L[ℝ] ℝ) ∞
      (actualAmbientCurvatureCoordinateFourForm G E τ B hB) (e.baseSet ∩ τ.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  exact (actualAmbientCurvatureCoordinateFourForm_smoothAt G E e τ B hB hSU2 x hx.1 hx.2).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientFourFormCoordinates
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCompactFourFormContinuity -/
section

/-!
The original compact c2 four-form is continuous in the actual fixed tangent
coordinates, including original boundary points. Its derivative is the native
derivative of the original ambientCore map. This supplies pullback regularity
from the actual original connection and geometry, with no preferred-frame
measurability or assigned-curvature premise.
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
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientFourFormCoordinates
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCompactFourFormContinuity

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- The SAME original compact four-form in one fixed actual tangent chart. -/
def actualAmbientCompactC2CoordinateFourForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q₀ q : GlobalBlowup d) : (Model 4) [⋀^Fin 4]→L[ℝ] ℝ :=
  (actualAmbientCompactC2FourForm G E B hB q).compContinuousLinearMap
    ((trivializationAt (Model 4) (TangentSpace (𝓡∂ 4)) q₀).symmL ℝ q)

theorem actualAmbientCompactC2CoordinateFourForm_eq
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (q₀ q : GlobalBlowup d)
    (hq : letI := G.ambientCharts; letI := G.ambientManifold;
      ambientCore d q ∈
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) (ambientCore d q₀)).baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualAmbientCompactC2CoordinateFourForm G E B hB q₀ q =
      (8 * Real.pi ^ 2)⁻¹ •
        (actualAmbientCurvatureCoordinateFourForm G E
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) (ambientCore d q₀))
          B hB (ambientCore d q)).compContinuousLinearMap
            (inTangentCoordinates (𝓡∂ 4) (𝓡 4) id (ambientCore d)
              (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d)) q₀ q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [actualAmbientCompactC2CoordinateFourForm, actualAmbientCompactC2FourForm,
    actualAmbientCurvatureCoordinateFourForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, Function.comp_apply, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates, id_eq, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_continuousLinearMapAt _ hq]
  apply congrArg (fun z : Fin 4 → TangentSpace (𝓡 4) (ambientCore d q) =>
    (8 * Real.pi ^ 2)⁻¹ • actualAmbientCurvatureFourForm G E B hB (ambientCore d q) z)
  funext i
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_continuousLinearMapAt _ hq]

/-- Actual continuity follows from the native derivative of the SAME original
core map and the proved actual original curvature coordinates. -/
theorem actualAmbientCompactC2CoordinateFourForm_continuousAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (q₀ : GlobalBlowup d) :
    ContinuousAt (actualAmbientCompactC2CoordinateFourForm G E B hB q₀) q₀ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let e := trivializationAt SU2Model E.AmbientFiber (ambientCore d q₀)
  let τ := trivializationAt (Model 4) (TangentSpace (𝓡 4)) (ambientCore d q₀)
  let Φ := actualAmbientCurvatureCoordinateFourForm G E τ B hB
  let D := inTangentCoordinates (𝓡∂ 4) (𝓡 4) id (ambientCore d)
    (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d)) q₀
  have hΦ : ContinuousAt (fun q => Φ (ambientCore d q)) q₀ :=
    (actualAmbientCurvatureCoordinateFourForm_smoothAt G E e τ B hB hSU2
      (ambientCore d q₀) (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).continuousAt.comp
        G.ambientCore_smooth.continuous.continuousAt
  have hD : ContinuousAt D q₀ :=
    ((G.ambientCore_smooth q₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hL : ContinuousAt
      (fun q => ContinuousAlternatingMap.compContinuousLinearMapCLM (D q) :
        GlobalBlowup d → ((Model 4) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ]
          ((Model 4) [⋀^Fin 4]→L[ℝ] ℝ)) q₀ :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp hD
  have hP := hL.clm_apply hΦ
  have hS : ContinuousAt
      (fun q => (8 * Real.pi ^ 2)⁻¹ • (Φ (ambientCore d q)).compContinuousLinearMap (D q)) q₀ := by
    simpa only [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, Pi.smul_apply] using!
      ((continuousAt_const : ContinuousAt
        (fun _ : GlobalBlowup d => (8 * Real.pi ^ 2)⁻¹) q₀).smul hP)
  apply hS.congr_of_eventuallyEq
  filter_upwards [G.ambientCore_smooth.continuous.continuousAt.preimage_mem_nhds
    (τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with q hq
  exact actualAmbientCompactC2CoordinateFourForm_eq G E B hB q₀ q hq

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCompactFourFormContinuity
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCoordinateFiniteness -/
section

/-!
Local finiteness of the two ORIGINAL reference coordinate measures.
The native density is the actual smooth density already constructed for the
blowup. The exterior measure is the actual pullback of Lebesgue measure by
the existing ambient inverse chart. Its true boundary coordinate domain is
locally closed, and is not asserted to be open in ambient four-space.
No connection, characteristic integrability or finite-measure hypothesis is
introduced. Global reference-measure finiteness is a separate next step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCoordinateFiniteness

variable {K : Representative}

theorem actualNativeCoordinateDomain_isOpen (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    IsOpen (globalSiteCoordinateDomain d y b) := by
  rw [globalSiteCoordinateDomain_eq_target]
  exact (globalCompactFormNativeChart d y b).open_target

theorem actualNativeCoordinateDomain_locallyCompact (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    LocallyCompactSpace (globalSiteCoordinateDomain d y b) :=
  (actualNativeCoordinateDomain_isOpen d y b).locallyCompactSpace

theorem actualNativeReferenceCoordinateMeasure_locallyFinite (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    IsLocallyFiniteMeasure (globalNativeReferenceCoordinateMeasure d y b) := by
  let mu : Measure (ℂ × ℂ) :=
    volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v))
  letI : IsLocallyFiniteMeasure mu :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (globalReferenceNativeDensity_smooth d y b).continuous
  letI : LocallyCompactSpace (globalSiteCoordinateDomain d y b) :=
    actualNativeCoordinateDomain_locallyCompact d y b
  letI : IsFiniteMeasureOnCompacts
      (mu.comap (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ)) :=
    IsFiniteMeasureOnCompacts.comap' mu continuous_subtype_val
      (MeasurableEmbedding.subtype_coe (globalSiteCoordinateDomain_measurable d y b))
  change IsLocallyFiniteMeasure
    (mu.comap (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ))
  infer_instance

theorem actualExteriorCoordinateDomain_locallyClosed (d : ImmersedDisk K)
    (a : globalExteriorOpen d) :
    IsLocallyClosed (globalExteriorCoordinateDomain d a) := by
  refine ⟨(𝓡∂ 4).symm ⁻¹' (globalExteriorChart d a).target,
    range (𝓡∂ 4),
    (globalExteriorChart d a).open_target.preimage (𝓡∂ 4).continuous_symm,
    (𝓡∂ 4).isClosed_range, ?_⟩
  exact OpenPartialHomeomorph.extend_target (globalExteriorChart d a)

theorem actualExteriorCoordinateDomain_locallyCompact (d : ImmersedDisk K)
    (a : globalExteriorOpen d) :
    LocallyCompactSpace (globalExteriorCoordinateDomain d a) :=
  (actualExteriorCoordinateDomain_locallyClosed d a).locallyCompactSpace

theorem actualExteriorCoordinateAmbient_continuous (d : ImmersedDisk K)
    (a : globalExteriorOpen d) :
    Continuous (globalExteriorCoordinateAmbient d a) := by
  change Continuous ((globalExteriorCoordinateDomain d a).domRestrict
    (oldShellAmbientChartAt d a.val).ambient.symm)
  exact continuousOn_iff_continuous_restrict.mp
    ((oldShellAmbientChartAt d a.val).ambient.continuousOn_symm.mono
      (globalExteriorChart_extended_target_subset d a))

theorem actualExteriorJacobianMeasure_locallyFinite (d : ImmersedDisk K)
    (a : globalExteriorOpen d) :
    IsLocallyFiniteMeasure (globalExteriorJacobianMeasure d a) := by
  letI : LocallyCompactSpace (globalExteriorCoordinateDomain d a) :=
    actualExteriorCoordinateDomain_locallyCompact d a
  rw [globalExteriorJacobianMeasure_comap]
  letI : IsFiniteMeasureOnCompacts
      ((volume : Measure E4).comap (globalExteriorCoordinateAmbient d a)) :=
    IsFiniteMeasureOnCompacts.comap' volume
      (actualExteriorCoordinateAmbient_continuous d a)
      (globalExteriorCoordinateAmbient_measurableEmbedding d a)
  infer_instance

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCoordinateFiniteness
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceMeasureFinite -/
section

/-!
Finite total mass of the SAME original globalReferenceMeasure.
Actual native and exterior parameter maps identify open chart sources with
their true coordinate domains. The existing exact chart measure laws turn
finite coordinate neighborhoods into finite original-measure neighborhoods.
The actual original blowup compactness then gives finite total mass.
No connection or desired characteristic-integrability condition is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceCoordinateFiniteness

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceMeasureFinite

private theorem finiteAtOpenParameter
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X]
    (mu : Measure X) (nu : Measure Y) [IsLocallyFiniteMeasure nu]
    (f : Y → X) (hf : Topology.IsOpenEmbedding f) (hm : MeasurableEmbedding f)
    (hmap : mu.restrict (range f) = Measure.map f nu) (y : Y) :
    mu.FiniteAtFilter (𝓝 (f y)) := by
  obtain ⟨U, hy, hU, hfinite⟩ := nu.exists_isOpen_measure_lt_top y
  have hO : IsOpen (f '' U) := hf.isOpenMap U hU
  have hsub : f '' U ⊆ range f := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩
  refine ⟨f '' U, hO.mem_nhds ⟨y, hy, rfl⟩, ?_⟩
  calc
    mu (f '' U) = (mu.restrict (range f)) (f '' U) := by
      rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.mpr hsub]
    _ = (Measure.map f nu) (f '' U) := by rw [hmap]
    _ = nu U := by
      rw [Measure.map_apply hm.measurable hO.measurableSet,
        Set.preimage_image_eq _ hf.injective]
    _ < ⊤ := hfinite

variable {K : Representative}

theorem actualNativeCoordinateParameter_openEmbedding (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    Topology.IsOpenEmbedding (globalSiteCoordinateParameter d y b) := by
  let e := globalCompactFormNativeChart d y b
  let h : globalSiteCoordinateDomain d y b ≃ₜ e.source :=
    (Homeomorph.setCongr (globalSiteCoordinateDomain_eq_target d y b)).trans
      e.toHomeomorphSourceTarget.symm
  have he : globalSiteCoordinateParameter d y b =
      (Subtype.val : e.source → GlobalBlowup d) ∘ h := by
    funext v
    rw [globalSiteCoordinateParameter_eq_inverse]
    rfl
  rw [he]
  exact e.open_source.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem actualNativeCoordinateParameter_range (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    range (globalSiteCoordinateParameter d y b) =
      (globalCompactFormNativeChart d y b).source := by
  ext q
  constructor
  · rintro ⟨v, rfl⟩
    rw [globalSiteCoordinateParameter_eq_inverse]
    exact (globalCompactFormNativeChart d y b).map_target
      (by simpa only [globalSiteCoordinateDomain_eq_target] using v.property)
  · intro hq
    have hv : (globalCompactFormNativeChart d y b) q ∈
        globalSiteCoordinateDomain d y b := by
      rw [globalSiteCoordinateDomain_eq_target]
      exact (globalCompactFormNativeChart d y b).map_source hq
    refine ⟨⟨(globalCompactFormNativeChart d y b) q, hv⟩, ?_⟩
    rw [globalSiteCoordinateParameter_eq_inverse]
    exact (globalCompactFormNativeChart d y b).left_inv hq

def actualExteriorExtendedPartialHomeomorph (d : ImmersedDisk K)
    (a : globalExteriorOpen d) : PartialHomeomorph (GlobalBlowup d) E4 where
  toPartialEquiv := (globalExteriorChart d a).extend (𝓡∂ 4)
  continuousOn_toFun := (globalExteriorChart d a).continuousOn_extend
  continuousOn_invFun := (globalExteriorChart d a).continuousOn_extend_symm

theorem actualExteriorCoordinateParameter_openEmbedding (d : ImmersedDisk K)
    (a : globalExteriorOpen d) :
    Topology.IsOpenEmbedding (globalExteriorCoordinateParameter d a) := by
  let e := actualExteriorExtendedPartialHomeomorph d a
  let h := e.toHomeomorphSourceTarget.symm
  have hopen : IsOpen e.source := by
    change IsOpen ((globalExteriorChart d a).extend (𝓡∂ 4)).source
    rw [OpenPartialHomeomorph.extend_source]
    exact (globalExteriorChart d a).open_source
  have he : globalExteriorCoordinateParameter d a =
      (Subtype.val : e.source → GlobalBlowup d) ∘ h := by
    funext v
    rfl
  rw [he]
  exact hopen.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem actualGlobalReferenceMeasure_locallyFinite (d : ImmersedDisk K) :
    IsLocallyFiniteMeasure (globalReferenceMeasure d) := by
  refine ⟨fun q => ?_⟩
  rcases globalReferenceVolumeCharts_cover d q with ⟨a, hq⟩ | ⟨y, b, hq⟩
  · have hrange : q ∈ range (globalExteriorCoordinateParameter d a) := by
      rw [globalExteriorCoordinateParameter_range]
      exact hq
    obtain ⟨v, rfl⟩ := hrange
    letI : IsLocallyFiniteMeasure (globalExteriorJacobianMeasure d a) :=
      actualExteriorJacobianMeasure_locallyFinite d a
    exact finiteAtOpenParameter (globalReferenceMeasure d) (globalExteriorJacobianMeasure d a)
      (globalExteriorCoordinateParameter d a)
      (actualExteriorCoordinateParameter_openEmbedding d a)
      (globalExteriorCoordinateParameter_measurableEmbedding d a)
      (by rw [globalExteriorCoordinateParameter_range]
          exact globalReferenceMeasure_exterior_chart d a) v
  · have hrange : q ∈ range (globalSiteCoordinateParameter d y b) := by
      rw [actualNativeCoordinateParameter_range]
      exact hq
    obtain ⟨v, rfl⟩ := hrange
    letI : IsLocallyFiniteMeasure (globalNativeReferenceCoordinateMeasure d y b) :=
      actualNativeReferenceCoordinateMeasure_locallyFinite d y b
    exact finiteAtOpenParameter (globalReferenceMeasure d) (globalNativeReferenceCoordinateMeasure d y b)
      (globalSiteCoordinateParameter d y b)
      (actualNativeCoordinateParameter_openEmbedding d y b)
      (globalSiteCoordinateParameter_measurableEmbedding d y b)
      (by rw [actualNativeCoordinateParameter_range]
          exact globalReferenceMeasure_native_map d y b) v

theorem actualGlobalReferenceMeasure_finite (d : ImmersedDisk K) :
    IsFiniteMeasure (globalReferenceMeasure d) := by
  letI : IsLocallyFiniteMeasure (globalReferenceMeasure d) :=
    actualGlobalReferenceMeasure_locallyFinite d
  infer_instance

theorem actualGlobalReferenceMeasure_univ_lt_top (d : ImmersedDisk K) :
    globalReferenceMeasure d univ < ⊤ := by
  letI : IsFiniteMeasure (globalReferenceMeasure d) := actualGlobalReferenceMeasure_finite d
  exact measure_lt_top _ _

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceMeasureFinite
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCharacteristicIntegrability -/
section

/-!
Continuity and actual integrability of the ORIGINAL ambientC2Density. The
original compact pullback, original globalReferenceFourVolume and original
globalReferenceMeasure are retained. The complete original atlas is used with
its true half-space targets at boundary points. Pointwise preferred charts
are removed by the already proved exact top-form ratio, never assumed regular.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology MeasureTheory
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCompactFourFormContinuity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceMeasureFinite

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCharacteristicIntegrability

variable {K : Representative} {d : ImmersedDisk K}

private def actualCompactFormCoordinates (α : GlobalBlowupFourForm d)
    (q₀ q : GlobalBlowup d) : (Model 4) [⋀^Fin 4]→L[ℝ] ℝ :=
  (α q).compContinuousLinearMap
    ((trivializationAt (Model 4) (TangentSpace (𝓡∂ 4)) q₀).symmL ℝ q)

/-- Transfer fixed tangent-coordinate continuity to the actual complete
extended-chart atlas, keeping the derivative WITHIN the original half-space. -/
private theorem actualExtendedForm_continuousOn
    (α : GlobalBlowupFourForm d)
    (hα : ∀ q₀, ContinuousAt (actualCompactFormCoordinates α q₀) q₀)
    (a : GlobalBlowupPieces d) :
    ContinuousOn (globalFourFormExtendedChart d α a)
      ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
  let c := (globalPieceChart d a).extend (𝓡∂ 4)
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  have hc : ContMDiffOn 𝓘(ℝ, E4) (𝓡∂ 4) ∞ c.symm c.target := by
    convert contMDiffOn_extend_symm hm using 1
    rw [OpenPartialHomeomorph.extend_target, (𝓡∂ 4).image_eq]
  intro v₀ hv₀
  have hvS : v₀ ∈ range (𝓡∂ 4) :=
    (globalPieceChart d a).extend_target_subset_range hv₀
  have hf : ContMDiffWithinAt 𝓘(ℝ, E4) (𝓡∂ 4) ∞ c.symm (range (𝓡∂ 4)) v₀ :=
    (hc v₀ hv₀).mono_of_mem_nhdsWithin (globalExtendedChart_target_nhds d a v₀ hv₀)
  let σ := trivializationAt (Model 4) (TangentSpace (𝓡∂ 4)) (c.symm v₀)
  let D := inTangentCoordinates 𝓘(ℝ, E4) (𝓡∂ 4) id c.symm
    (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) c.symm (range (𝓡∂ 4))) v₀
  have hD : ContinuousWithinAt D (range (𝓡∂ 4)) v₀ :=
    (hf.mfderivWithin_const (m := 0) (by simp) hvS (𝓡∂ 4).uniqueMDiffOn).continuousWithinAt
  have hF : ContinuousWithinAt
      (fun v => actualCompactFormCoordinates α (c.symm v₀) (c.symm v)) (range (𝓡∂ 4)) v₀ :=
    (hα (c.symm v₀)).comp_continuousWithinAt hf.continuousWithinAt
  have hL : ContinuousWithinAt
      (fun v => ContinuousAlternatingMap.compContinuousLinearMapCLM (D v) :
        E4 → ((Model 4) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (E4 [⋀^Fin 4]→L[ℝ] ℝ))
      (range (𝓡∂ 4)) v₀ :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp_continuousWithinAt hD
  have hP := hL.clm_apply hF
  have he : globalFourFormExtendedChart d α a =ᶠ[𝓝[range (𝓡∂ 4)] v₀]
      (fun v => (actualCompactFormCoordinates α (c.symm v₀) (c.symm v)).compContinuousLinearMap (D v)) := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
      (σ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with v hv
    have hv' : c.symm v ∈ σ.baseSet := hv
    apply ContinuousAlternatingMap.ext
    intro z
    simp only [globalFourFormExtendedChart, globalExtendedChartTangent,
      actualCompactFormCoordinates, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_apply, D, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      id_eq, ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space,
      ContinuousLinearMap.one_apply]
    change (α (c.symm v)) (fun i =>
      mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) c.symm (range (𝓡∂ 4)) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (z i))) =
      (α (c.symm v)) (fun i => σ.symmL ℝ (c.symm v)
        (σ.continuousLinearMapAt ℝ (c.symm v)
          (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) c.symm (range (𝓡∂ 4)) v
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (z i)))))
    simp only [Trivialization.symmL_continuousLinearMapAt σ hv']
  exact (hP.congr_of_eventuallyEq_of_mem he hvS).mono
    (globalPieceChart d a).extend_target_subset_range

private theorem actualReferenceExtendedCoefficient_ne_zero
    (a : GlobalBlowupPieces d) (v : E4)
    (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) a v ≠ 0 := by
  have h := globalReferenceFourVolume_orientation d a v hv
  intro hz
  change globalFourFormExtendedChart d (globalReferenceFourVolume d) a v
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = 0 at hz
  rw [hz, mul_zero] at h
  exact (lt_irrefl 0) h

/-- The exact ORIGINAL volume ratio is continuous once its actual chart
coefficients are continuous. The denominator is supplied by the original
proved nonvanishing volume; no preferred-frame continuity is needed. -/
private theorem actualGlobalRatio_continuous
    (α : GlobalBlowupFourForm d)
    (hα : ∀ a : GlobalBlowupPieces d, ContinuousOn (globalFourFormExtendedChart d α a)
      ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    Continuous (fun q => globalBlowupFourFormRatio d q (α q)) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d q
  let c := (globalPieceChart d a).extend (𝓡∂ 4)
  let q := globalBlowupQuotient d a
  have hq : q ∈ c.source := by
    simpa only [c, q, OpenPartialHomeomorph.extend_source] using globalPieceChart_mem_source d a
  have hv : c q ∈ c.target := c.map_source hq
  let β := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hN : ContinuousWithinAt (globalFourFormExtendedCoefficient d α a) c.target (c q) :=
    (ContinuousAlternatingMap.apply ℝ E4 ℝ β).continuous.continuousAt.comp_continuousWithinAt (hα a _ hv)
  have hV : ContinuousWithinAt
      (globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) a) c.target (c q) :=
    (ContinuousAlternatingMap.apply ℝ E4 ℝ β).continuous.continuousAt.comp_continuousWithinAt
      ((globalReferenceFourVolume_smooth_charts d a).continuousOn _ hv)
  have hR := hN.div hV (actualReferenceExtendedCoefficient_ne_zero a (c q) hv)
  have hC : ContinuousWithinAt
      (fun v => globalBlowupFourFormRatio d (c.symm v) (α (c.symm v))) c.target (c q) := by
    apply hR.congr_of_mem _ hv
    intro v hv
    change globalBlowupFourFormRatio d (c.symm v) (α (c.symm v)) =
      globalFourFormExtendedCoefficient d α a v /
        globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) a v
    rw [globalFourFormExtendedCoefficient_ratio,
      mul_div_cancel_right₀ _ (actualReferenceExtendedCoefficient_ne_zero a v hv)]
  have he := hC.comp ((globalPieceChart d a).continuousOn_extend _ hq) c.mapsTo
  have hE : ContinuousWithinAt
      (fun q => globalBlowupFourFormRatio d q (α q)) c.source q := by
    apply he.congr_of_mem _ hq
    intro y hy
    dsimp only [Function.comp_apply]
    rw [c.left_inv hy]
  exact hE.continuousAt (by
    change c.source ∈ 𝓝 q
    simpa only [c, q, OpenPartialHomeomorph.extend_source] using
      (globalPieceChart d a).open_source.mem_nhds (globalPieceChart_mem_source d a))

universe u
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The SAME original compact c2 form has continuous coefficients in every
original chart, including the true half-space chart targets at the boundary. -/
theorem actualAmbientCompactC2FourForm_extended_continuous
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) (a : GlobalBlowupPieces d) :
    ContinuousOn (globalFourFormExtendedChart d (actualAmbientCompactC2FourForm G E B hB) a)
      ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
  apply actualExtendedForm_continuousOn
  intro q
  exact actualAmbientCompactC2CoordinateFourForm_continuousAt G E B hB hSU2 q

/-- Actual continuity of the unchanged ORIGINAL c2 density. -/
theorem actualAmbientC2Density_continuous
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) :
    Continuous (ambientC2Density E B) := by
  have h := actualGlobalRatio_continuous (actualAmbientCompactC2FourForm G E B hB)
    (actualAmbientCompactC2FourForm_extended_continuous G E B hB hSU2)
  exact h.congr (fun q => (actualAmbientC2Density_eq_ratio G E B hB q).symm)

/-- The original compact geometry and SAME finite reference measure supply
actual original KIntegrable for EVERY original smooth SU2 native connection. -/
theorem actualAmbientSmoothSU2_KIntegrable
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B) : KIntegrable E B := by
  letI : IsFiniteMeasure (globalReferenceMeasure d) := actualGlobalReferenceMeasure_finite d
  exact (actualAmbientC2Density_continuous G E B hB hSU2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem actualOriginalAmbientFramedReference_KIntegrable
    (B : AmbientConnection E) (hB : AmbientFramedReference E B) : KIntegrable E B :=
  actualAmbientSmoothSU2_KIntegrable G E B hB.2.1 hB.1

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCharacteristicIntegrability
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates -/
section

/-!
Actual local coordinates in the ORIGINAL range of an ARBITRARY supplied
NormalReduction. No globally chosen normal reduction or nonvanishing section
is substituted. The two projected vectors of each original ambient frame
cover its actual surface baseSet by nonvanishing loci. On each such locus the
literal normalized projected vector spans the original ReducedFiber, with
its inherited norm and actual inner-product coordinates.

This is the algebraic input for the still-required smooth local atlas on the
predetermined induced reduced total-space topology. Openness, topology and
bundle gluing are not assumed or claimed here. The actual original reduction
end condition identifies the projected first vector on both complete ends.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

/-- The literal original projection fixes its own range. -/
theorem actualGenericSurfaceProjection_fixes_range (p : Surface d)
    (v : E.AmbientFiber (surfaceMap d p))
    (hv : v ∈ LinearMap.range (surfaceProjection E R p).toLinearMap) :
    surfaceProjection E R p v = v := by
  obtain ⟨w, rfl⟩ := hv
  exact R.idempotent ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩ w

theorem actualGenericReducedFiber_finrank (p : Surface d) :
    Module.finrank ℂ (ReducedFiber E R p) = 1 :=
  R.rank_one ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The actual projection of an original ambient frame column. -/
def actualGenericReducedProjectedVector (j : Fin 2) (p : Surface d) :
    E.AmbientFiber (surfaceMap d p) :=
  surfaceProjection E R p (e.symmL ℂ (surfaceMap d p) (EuclideanSpace.basisFun (Fin 2) ℂ j))

/-- This domain is a concrete set defined by the original projection. Its
openness is a separate smoothness obligation, not a structure assumption. -/
def actualGenericReducedFrameDomain (j : Fin 2) : Set (Surface d) :=
  {p | surfaceMap d p ∈ e.baseSet ∧ actualGenericReducedProjectedVector G E R e j p ≠ 0}

/-- At every original frame-domain point, at least one of the TWO projected
columns is nonzero. Thus the local-coordinate domains actually cover. -/
theorem actualGenericReducedFrameDomain_cover (p : Surface d)
    (hp : surfaceMap d p ∈ e.baseSet) :
    ∃ j : Fin 2, p ∈ actualGenericReducedFrameDomain G E R e j := by
  classical
  by_contra h
  have hz : ∀ j : Fin 2, actualGenericReducedProjectedVector G E R e j p = 0 := by
    intro j
    by_contra hj
    exact h ⟨j, hp, hj⟩
  have hP : surfaceProjection E R p = 0 := by
    ext w
    let c := e.continuousLinearMapAt ℂ (surfaceMap d p) w
    have hw : e.symmL ℂ (surfaceMap d p) c = w := e.symmL_continuousLinearMapAt hp w
    rw [← hw, ← (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr c,
      map_sum, map_sum]
    simp only [map_smul]
    change (∑ j : Fin 2, (EuclideanSpace.basisFun (Fin 2) ℂ).repr c j •
      actualGenericReducedProjectedVector G E R e j p) = 0
    simp only [hz, smul_zero, Finset.sum_const_zero]
  have hr := actualGenericReducedFiber_finrank G E R p
  change Module.finrank ℂ (LinearMap.range (surfaceProjection E R p).toLinearMap) = 1 at hr
  rw [hP] at hr
  change Module.finrank ℂ (LinearMap.range
    (0 : E.AmbientFiber (surfaceMap d p) →ₗ[ℂ] E.AmbientFiber (surfaceMap d p))) = 1 at hr
  rw [LinearMap.range_zero, finrank_bot] at hr
  exact Nat.zero_ne_one hr

/-- Positive radial normalization in the SAME original physical fiber. -/
def actualGenericReducedLocalUnit (j : Fin 2) (p : Surface d) :
    E.AmbientFiber (surfaceMap d p) :=
  (‖actualGenericReducedProjectedVector G E R e j p‖ : ℂ)⁻¹ •
    actualGenericReducedProjectedVector G E R e j p

theorem actualGenericReducedLocalUnit_mem (j : Fin 2) (p : Surface d) :
    actualGenericReducedLocalUnit G E R e j p ∈
      LinearMap.range (surfaceProjection E R p).toLinearMap :=
  (LinearMap.range (surfaceProjection E R p).toLinearMap).smul_mem _ ⟨_, rfl⟩

theorem actualGenericReducedLocalUnit_norm (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    ‖actualGenericReducedLocalUnit G E R e j p‖ = 1 := by
  have hn : ‖actualGenericReducedProjectedVector G E R e j p‖ ≠ 0 := norm_ne_zero_iff.mpr hp.2
  simp only [actualGenericReducedLocalUnit, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ hn

theorem actualGenericReducedLocalUnit_ne_zero (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    actualGenericReducedLocalUnit G E R e j p ≠ 0 := by
  intro h
  have hn := actualGenericReducedLocalUnit_norm G E R e j p hp
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem actualGenericReducedRange_eq_localUnitSpan (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    LinearMap.range (surfaceProjection E R p).toLinearMap =
      ℂ ∙ actualGenericReducedLocalUnit G E R e j p :=
  _root_.eq_span_singleton_of_mem_of_finrank_eq_one
    (actualGenericReducedFiber_finrank G E R p)
    (actualGenericReducedLocalUnit_mem G E R e j p)
    (actualGenericReducedLocalUnit_ne_zero G E R e j p hp)

/-- Scalar multiplication by the ACTUAL unit vector, with codomain exactly
the original projection-range subtype. No line carrier is replaced. -/
def actualGenericReducedLocalFrame (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    ℂ ≃ₗᵢ[ℂ] ReducedFiber E R p := by
  let u := actualGenericReducedLocalUnit G E R e j p
  have hu := actualGenericReducedLocalUnit_ne_zero G E R e j p hp
  let L : ℂ ≃ₗᵢ[ℂ] (ℂ ∙ u) :=
    { toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℂ _ u hu
      norm_map' := by
        intro c
        change ‖c • actualGenericReducedLocalUnit G E R e j p‖ = ‖c‖
        rw [norm_smul, actualGenericReducedLocalUnit_norm G E R e j p hp, mul_one] }
  exact L.trans (LinearIsometryEquiv.ofEq _ _
    (actualGenericReducedRange_eq_localUnitSpan G E R e j p hp).symm)

def actualGenericReducedLocalCoordinates (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) :
    ReducedFiber E R p ≃ₗᵢ[ℂ] ℂ :=
  (actualGenericReducedLocalFrame G E R e j p hp).symm

theorem actualGenericReducedLocalFrame_apply (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) (c : ℂ) :
    (actualGenericReducedLocalFrame G E R e j p hp c : E.AmbientFiber (surfaceMap d p)) =
      c • actualGenericReducedLocalUnit G E R e j p := rfl

theorem actualGenericReducedLocalCoordinates_smul_unit (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) (w : ReducedFiber E R p) :
    actualGenericReducedLocalCoordinates G E R e j p hp w •
      actualGenericReducedLocalUnit G E R e j p = (w : E.AmbientFiber (surfaceMap d p)) :=
  congrArg Subtype.val ((actualGenericReducedLocalFrame G E R e j p hp).apply_symm_apply w)

/-- Literal physical inner-product coordinates, needed for the actual induced
topology and smooth overlap proof; no chosen abstract coordinate is introduced. -/
theorem actualGenericReducedLocalCoordinates_apply (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j) (w : ReducedFiber E R p) :
    actualGenericReducedLocalCoordinates G E R e j p hp w =
      inner ℂ (actualGenericReducedLocalUnit G E R e j p) (w : E.AmbientFiber (surfaceMap d p)) := by
  rw [← actualGenericReducedLocalCoordinates_smul_unit G E R e j p hp w,
    inner_smul_right, inner_self_eq_norm_sq_to_K,
    actualGenericReducedLocalUnit_norm G E R e j p hp]
  simp

/-- The original Hermitian projection is the actual unit-vector rank-one
operator on each of the supplied local domains, for every ambient fiber vector. -/
theorem actualGenericSurfaceProjection_localFormula (j : Fin 2) (p : Surface d)
    (hp : p ∈ actualGenericReducedFrameDomain G E R e j)
    (w : E.AmbientFiber (surfaceMap d p)) :
    surfaceProjection E R p w = inner ℂ (actualGenericReducedLocalUnit G E R e j p) w •
      actualGenericReducedLocalUnit G E R e j p := by
  let v : ReducedFiber E R p := ⟨surfaceProjection E R p w, ⟨w, rfl⟩⟩
  have hu : surfaceProjection E R p (actualGenericReducedLocalUnit G E R e j p) =
      actualGenericReducedLocalUnit G E R e j p :=
    actualGenericSurfaceProjection_fixes_range G E R p _ (actualGenericReducedLocalUnit_mem G E R e j p)
  have hi : inner ℂ (actualGenericReducedLocalUnit G E R e j p) (surfaceProjection E R p w) =
      inner ℂ (actualGenericReducedLocalUnit G E R e j p) w := by
    have h := R.hermitian ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩
      (actualGenericReducedLocalUnit G E R e j p) w
    change inner ℂ (surfaceProjection E R p (actualGenericReducedLocalUnit G E R e j p)) w =
      inner ℂ (actualGenericReducedLocalUnit G E R e j p) (surfaceProjection E R p w) at h
    rw [hu] at h
    exact h.symm
  have he := actualGenericReducedLocalCoordinates_smul_unit G E R e j p hp v
  rw [actualGenericReducedLocalCoordinates_apply] at he
  change inner ℂ (actualGenericReducedLocalUnit G E R e j p) (surfaceProjection E R p w) •
    actualGenericReducedLocalUnit G E R e j p = surfaceProjection E R p w at he
  rw [hi] at he
  exact he.symm

/-- On the whole original outer end, the arbitrary reduction's prescribed
projection fixes the SAME literal supplied first frame column. -/
theorem actualGenericReducedProjectedVector_outerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    actualGenericReducedProjectedVector G E R E.outer 0 (outerSurfaceEnd d p) =
      E.outer.symmL ℂ (surfaceMap d (outerSurfaceEnd d p))
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  have h := (hR.1 p).2 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  simpa [actualGenericReducedProjectedVector] using h

theorem actualGenericReducedProjectedVector_innerEnd
    (hR : ReductionEndCondition E R) (p : Circle × EndTime) :
    letI := G.ambientCharts
    actualGenericReducedProjectedVector G E R E.inner 0 (innerSurfaceEnd d p) =
      E.inner.symmL ℂ (surfaceMap d (innerSurfaceEnd d p))
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  letI := G.ambientCharts
  have h := (hR.2 p).2 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  simpa [actualGenericReducedProjectedVector] using h

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity -/
section

/-!
The ORIGINAL arbitrary reduction's actual smooth projection supplies smooth
model coordinates on every original frame domain and OPEN nonzero-column
loci over the literal embedded surface. The proof uses exactly the inclusion
pullback topology in NormalReduction.smooth, with its existing original
bundle atlas. No smoothness of an unrelated selected projection is reused.

This supplies the actual open local-cover input for constructing a generic
ReducedLineGeometry on the prescribed induced topology. A full local reduced
atlas, its gluing, and characteristic references remain subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineLocalCoordinates

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
local instance actualGenericNeighborhoodModelProductTopology :
    TopologicalSpace (R.neighborhood × SU2Model) :=
  @instTopologicalSpaceProd R.neighborhood SU2Model inferInstance inferInstance

/-- The actual surface point in the given reduction's own neighborhood. -/
def actualGenericSurfaceReductionPoint (p : Surface d) : R.neighborhood :=
  ⟨surfaceMap d p, R.contains_surface (mem_range_self p)⟩

theorem actualGenericSurfaceReductionPoint_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiff (𝓡 2) (𝓡 4) ∞ (actualGenericSurfaceReductionPoint G E R) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply (ContMDiff.subtypeVal_comp_iff R.neighborhood
    (actualGenericSurfaceReductionPoint G E R)).mp
  exact G.surfaceEmbedding.contMDiff

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Actual matrix evaluation in the SAME original ambient frame. -/
def actualGenericProjectionModel (z : R.neighborhood × SU2Model) : SU2Model :=
  (e (TotalSpace.mk' SU2Model z.1.val
    (R.projection z.1 (e.symmL ℂ z.1.val z.2)))).2

/-- The given smooth projection, sandwiched between the actual original
pullback frame maps. All native topology/atlas instances remain the original ones. -/
theorem actualGenericProjectionModel_smoothOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ (actualGenericProjectionModel G E R e)
      {z : R.neighborhood × SU2Model | z.1.val ∈ e.baseSet} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : C(R.neighborhood, Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : ContMDiffMap (𝓡 4) (𝓡 4) R.neighborhood (Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val (I := 𝓡 4) (U := R.neighborhood) (n := ∞)⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
  letI := VectorBundle.pullback (𝕜 := ℝ) (F := SU2Model) (E := E.AmbientFiber) inc
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : R.neighborhood → Ambient d) *ᵖ E.AmbientFiber)
      (𝓡 4) := ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  letI := FiberBundle.chartedSpace (B := R.neighborhood) (HB := Model 4)
    (F := SU2Model) (E := ((inc : R.neighborhood → Ambient d) *ᵖ E.AmbientFiber))
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  let U : Set (R.neighborhood × SU2Model) := {z | z.1.val ∈ e.baseSet}
  let F : R.neighborhood × SU2Model →
      TotalSpace SU2Model ((inc : R.neighborhood → Ambient d) *ᵖ E.AmbientFiber) :=
    fun z => ⟨z.1, e.symmL ℂ z.1.val z.2⟩
  have hFsource : MapsTo F U ep.source := by
    intro z hz
    apply ep.mem_source.mpr
    exact hz
  have hF : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ F U := by
    apply (ep.contMDiffOn_iff (IM := ((𝓡 4).prod 𝓘(ℝ, SU2Model))) (IB := 𝓡 4) (n := ∞) hFsource).mpr
    refine ⟨contMDiffOn_fst, ?_⟩
    apply (contMDiffOn_snd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞
      (Prod.snd : R.neighborhood × SU2Model → SU2Model) U).congr
    intro z hz
    change (e (TotalSpace.mk' SU2Model z.1.val (e.symmL ℂ z.1.val z.2))).2 = z.2
    rw [e.symmL_apply hz]
    exact congrArg Prod.snd (e.apply_mk_symm hz z.2)
  let P : TotalSpace SU2Model ((inc : R.neighborhood → Ambient d) *ᵖ E.AmbientFiber) →
      TotalSpace SU2Model ((inc : R.neighborhood → Ambient d) *ᵖ E.AmbientFiber) :=
    fun z => ⟨z.proj, R.projection z.proj z.snd⟩
  have hP : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ P := R.smooth
  have hPF : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (P ∘ F) U := hP.comp_contMDiffOn hF
  have hPFsource : MapsTo (P ∘ F) U ep.source := by
    intro z hz
    apply ep.mem_source.mpr
    exact hz
  have hcoord := (ep.contMDiffOn_iff (IM := ((𝓡 4).prod 𝓘(ℝ, SU2Model))) (IB := 𝓡 4) (n := ∞) hPFsource).mp hPF
  exact hcoord.2

/-- Model coordinates of the actual projected ambient column on the surface. -/
def actualGenericReducedModelVector (j : Fin 2) (p : Surface d) : SU2Model :=
  actualGenericProjectionModel G E R e
    (actualGenericSurfaceReductionPoint G E R p, EuclideanSpace.basisFun (Fin 2) ℂ j)

theorem actualGenericReducedModelVector_eq (j : Fin 2) (p : Surface d) :
    actualGenericReducedModelVector G E R e j p =
      (e (TotalSpace.mk' SU2Model (surfaceMap d p)
        (actualGenericReducedProjectedVector G E R e j p))).2 := rfl

theorem actualGenericReducedModelVector_smoothOn (j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, SU2Model) ∞ (actualGenericReducedModelVector G E R e j)
      {p : Surface d | surfaceMap d p ∈ e.baseSet} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualGenericProjectionModel_smoothOn G E R e).comp
    (((actualGenericSurfaceReductionPoint_smooth G E R).prodMk contMDiff_const).contMDiffOn)
      (fun p hp => hp)

theorem actualGenericReducedModelVector_ne_zero_iff (j : Fin 2) (p : Surface d)
    (hp : surfaceMap d p ∈ e.baseSet) :
    actualGenericReducedModelVector G E R e j p ≠ 0 ↔
      actualGenericReducedProjectedVector G E R e j p ≠ 0 := by
  have he : actualGenericReducedModelVector G E R e j p =
      e.continuousLinearMapAt ℂ (surfaceMap d p)
        (actualGenericReducedProjectedVector G E R e j p) := by
    rw [actualGenericReducedModelVector_eq]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hp _).symm
  rw [he]
  constructor
  · intro h hz
    apply h
    rw [hz, map_zero]
  · intro h hz
    apply h
    have hi := congrArg (e.symmL ℂ (surfaceMap d p)) hz
    rwa [e.symmL_continuousLinearMapAt hp, map_zero] at hi

/-- The concrete nonzero-column loci are actually OPEN on the original
surface, as a consequence of the supplied original smooth projection. -/
theorem actualGenericReducedFrameDomain_isOpen (j : Fin 2) :
    IsOpen (actualGenericReducedFrameDomain G E R e j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hbase : IsOpen {p : Surface d | surfaceMap d p ∈ e.baseSet} :=
    e.open_baseSet.preimage G.surfaceEmbedding.isEmbedding.continuous
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hc := (actualGenericReducedModelVector_smoothOn G E R e j).contMDiffAt
    (hbase.mem_nhds hp.1)
  have hn := (actualGenericReducedModelVector_ne_zero_iff G E R e j p hp.1).mpr hp.2
  have hnonzero : {q : Surface d | actualGenericReducedModelVector G E R e j q ≠ 0} ∈ 𝓝 p :=
    hc.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hn)
  filter_upwards [hbase.mem_nhds hp.1, hnonzero] with q hq hne
  exact ⟨hq, (actualGenericReducedModelVector_ne_zero_iff G E R e j q hq).mp hne⟩

end KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedProjectionRegularity
end
end
