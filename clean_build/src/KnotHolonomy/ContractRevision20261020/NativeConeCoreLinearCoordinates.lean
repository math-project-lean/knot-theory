import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore

/-! Exact linearity of the original native fixed-cone coordinates and of
their L2 realization. The domain consists of the actual compact smooth
extended sections, before taking its graph closure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone

def nativeFieldCoordinateMap (K : Representative) (nu : ℝ) (z₀ : Circle) :
    NativeField K →ₗ[ℝ] (Complement K → RealForm) where
  toFun := fieldCoordinates K nu z₀
  map_add' u v := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c u := by
    funext p
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

def nativeSmoothFieldMap (K : Representative) : SmoothExtended K →ₗ[ℝ] NativeField K where
  toFun := smoothNativeField K
  map_add' u v := rfl
  map_smul' c u := rfl

def nativeSmoothCoordinateMap (K : Representative) (nu : ℝ) (z₀ : Circle) :
    SmoothExtended K →ₗ[ℝ] (Complement K → RealForm) :=
  (nativeFieldCoordinateMap K nu z₀).comp (nativeSmoothFieldMap K)

theorem nativeSmoothCoordinateMap_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K) :
    nativeSmoothCoordinateMap K nu z₀ u = fieldCoordinates K nu z₀ (smoothNativeField K u) := rfl

def nativeCompactSmoothCore (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Submodule ℝ (SmoothExtended K) where
  carrier := {u | HasCompactSupport (nativeSmoothCoordinateMap K nu z₀ u)}
  zero_mem' := by
    change HasCompactSupport (nativeSmoothCoordinateMap K nu z₀ 0)
    rw [map_zero]
    exact HasCompactSupport.zero
  add_mem' := by
    intro u v hu hv
    change HasCompactSupport (nativeSmoothCoordinateMap K nu z₀ (u+v))
    rw [map_add]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    change HasCompactSupport (nativeSmoothCoordinateMap K nu z₀ (c • u))
    rw [map_smul]
    change HasCompactSupport ((fun _ : Complement K => c) • nativeSmoothCoordinateMap K nu z₀ u)
    exact hu.smul_left

theorem nativeCompactSmoothCore_mem (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : nativeCompactSmoothCore K nu z₀) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u.val)) := u.property

def nativeLinearL2Realization {D X F : Type*}
    [AddCommGroup D] [Module ℝ D] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (T : D →ₗ[ℝ] (X → F)) (hT : ∀ u, MemLp (T u) 2 μ) :
    D →ₗ[ℝ] Lp F 2 μ where
  toFun u := (hT u).toLp (T u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(hT (u+v)).coeFn_toLp,(hT u).coeFn_toLp,(hT v).coeFn_toLp,
      Lp.coeFn_add ((hT u).toLp (T u)) ((hT v).toLp (T v))] with x huv hu hv hadd
    rw [huv,hadd]
    change T (u+v) x = ((hT u).toLp (T u)) x + ((hT v).toLp (T v)) x
    rw [hu,hv]
    exact congrFun (map_add T u v) x
  map_smul' c u := by
    change (hT (c • u)).toLp (T (c • u)) = c • (hT u).toLp (T u)
    apply Lp.ext
    filter_upwards [(hT (c • u)).coeFn_toLp,(hT u).coeFn_toLp,
      Lp.coeFn_smul c ((hT u).toLp (T u))] with x hcu hu hsmul
    rw [hcu,hsmul]
    change T (c • u) x = c • ((hT u).toLp (T u)) x
    rw [hu]
    exact congrFun (map_smul T c u) x

theorem nativeLinearL2Realization_ae {D X F : Type*}
    [AddCommGroup D] [Module ℝ D] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) (T : D →ₗ[ℝ] (X → F)) (hT : ∀ u, MemLp (T u) 2 μ) (u : D) :
    (nativeLinearL2Realization μ T hT u : X → F) =ᵐ[μ] T u := (hT u).coeFn_toLp

end KnotHolonomy.ContractRevision20261020.NativeFredholm
