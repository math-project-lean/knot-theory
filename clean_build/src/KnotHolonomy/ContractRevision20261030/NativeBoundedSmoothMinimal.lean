import KnotHolonomy.ContractRevision20261030.NativeConeCesaroEnergy
import KnotHolonomy.ContractRevision20261020.NativeConeHessianMaximalGraph

set_option maxHeartbeats 8000000

/-!
A bounded original smooth field with original input/output L2 lies in
the SAME original closed minimal graph.  This is proved by the literal
compact smooth cutoff sequence and its actual Hessian convergence; the
boundedness condition will be discharged for each original curvature
core slice.  No statement about arbitrary maximal domains is asserted.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261030.NativeBoundedSmoothMinimal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
open KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroEnergy

theorem nativeConeCesaroErrorCoordinates_eLpNorm_tendsto_zero (K : Representative)
    (n : ℕ) (hn : 0 < n) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ p : Complement K, ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) p‖ ≤ B) :
    Tendsto (fun N => eLpNorm (nativeConeCesaroErrorCoordinates K
      (nu := (n : ℝ)) (by exact_mod_cast hn.ne') z0 A hA hreg u N)
        2 (patchedConeMeasure K (n : ℝ))) atTop (𝓝 0) := by
  let F := nativeConeCesaroErrorCoordinates K
    (nu := (n : ℝ)) (by exact_mod_cast hn.ne') z0 A hA hreg u
  have he (N : ℕ) : eLpNorm (F N) 2 (patchedConeMeasure K (n : ℝ)) =
      (∫⁻ p, ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ))^((1 : ℝ)/2) := by
    dsimp only [F]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (nativeConeCesaroErrorCoordinates_continuous K _ z0 A hA hreg u N).aestronglyMeasurable]
    norm_num
  have hl : Tendsto (fun N => ∫⁻ p, ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ))
      atTop (𝓝 0) :=
    nativeConeCesaroErrorCoordinates_energy_tendsto_zero K n hn z0 A hA hreg u B hB hbound
  change Tendsto (fun N => eLpNorm (F N) 2 (patchedConeMeasure K (n : ℝ))) atTop (𝓝 0)
  simp_rw [he]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ)<1/2)] using
    hl.ennrpow_const ((1 : ℝ)/2)

theorem nativeBoundedSmooth_mem_minimal_graph (K : Representative)
    (n : ℕ) (hn : 0 < n) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ p : Complement K, ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) p‖ ≤ B)
    (hvalue : NativeMemL2 K (n : ℝ) z0 (smoothNativeField K u))
    (houtput : NativeMemL2 K (n : ℝ) z0 (smoothNativeField K
      (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn.ne') z0 A hA hreg u))) :
    (toH K (n : ℝ) z0 (smoothNativeField K u) hvalue,
      toH K (n : ℝ) z0 (smoothNativeField K
        (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn.ne') z0 A hA hreg u)) houtput) ∈
      (nativeClosedConeHessian K (Nat.cast_pos.mpr hn) z0 A hA hreg).graph := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let mu := patchedConeMeasure K (n : ℝ)
  let T := nativeConeExtendedHessian K hnr.ne' z0 A hA hreg
  let c := nativeConeCesaroCore K (n : ℝ) z0 u
  let U := fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u)
  let V := fieldCoordinates K (n : ℝ) z0 (smoothNativeField K (T u))
  let Uc := fun N => nativeCompactCoreCoordinateMap K z0 (c N)
  let Vc := fun N => nativeCompactCoreHessianCoordinateMap K hnr z0 A hA hreg (c N)
  let F := nativeConeCesaroErrorCoordinates K hnr.ne' z0 A hA hreg u
  let G := fun N p => nativeConeCesaroCutoff K N p • V p - V p
  have huc (N : ℕ) : MemLp (Uc N) 2 mu := nativeCompactCoreCoordinateMap_memLp K hnr z0 (c N)
  have hvc (N : ℕ) : MemLp (Vc N) 2 mu :=
    nativeCompactCoreHessianCoordinateMap_memLp K hnr z0 A hA hreg (c N)
  have hU : MemLp U 2 mu := hvalue
  have hV : MemLp V 2 mu := houtput
  have heuc (N : ℕ) : Uc N = fun p => nativeConeCesaroCutoff K N p • U p :=
    funext (nativeConeCesaroCore_coordinates K (n : ℝ) z0 u N)
  have hef (N : ℕ) : F N = Vc N - (fun p => nativeConeCesaroCutoff K N p • V p) := by
    funext p
    change nativeSmoothCoordinateMap K (n : ℝ) z0
        (T ((c N).val) - nativeConeSmoothMultiply K (nativeConeCesaroCutoff K N)
          (nativeConeCesaroCutoff_contMDiff K N) (T u)) p = _
    rw [(nativeSmoothCoordinateMap K (n : ℝ) z0).map_sub]
    change Vc N p - fieldCoordinates K (n : ℝ) z0 (smoothNativeField K
      (nativeConeSmoothMultiply K (nativeConeCesaroCutoff K N)
        (nativeConeCesaroCutoff_contMDiff K N) (T u))) p = _
    rw [nativeConeSmoothMultiply_coordinates]
    rfl
  have hd (N : ℕ) : Vc N - V = F N + G N := by
    rw [hef]
    funext p
    change Vc N p - V p =
      (Vc N p - nativeConeCesaroCutoff K N p • V p) +
        (nativeConeCesaroCutoff K N p • V p - V p)
    abel
  have hlimu : Tendsto (fun N => eLpNorm (Uc N-U) 2 mu) atTop (𝓝 0) := by
    have hh (N : ℕ) : Uc N-U = fun p => nativeConeCesaroCutoff K N p • U p-U p := by
      rw [heuc N]
      rfl
    simp_rw [hh]
    exact nativeConeCesaroCutoff_L2_value_tendsto K (n : ℝ) U hU
  have hlimf : Tendsto (fun N => eLpNorm (F N) 2 mu) atTop (𝓝 0) :=
    nativeConeCesaroErrorCoordinates_eLpNorm_tendsto_zero K n hn z0 A hA hreg u B hB hbound
  have hlimg : Tendsto (fun N => eLpNorm (G N) 2 mu) atTop (𝓝 0) :=
    nativeConeCesaroCutoff_L2_value_tendsto K (n : ℝ) V hV
  have hlimv : Tendsto (fun N => eLpNorm (Vc N-V) 2 mu) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N => eLpNorm (F N) 2 mu + eLpNorm (G N) 2 mu) atTop (𝓝 0) := by
      simpa only [zero_add] using hlimf.add hlimg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds hsum (fun _ => zero_le)
    intro N
    change eLpNorm (Vc N-V) 2 mu ≤ eLpNorm (F N) 2 mu+eLpNorm (G N) 2 mu
    rw [hd N]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hlu : Tendsto (fun N => nativeCompactCoreValueMap K hnr z0 (c N))
      atTop (𝓝 (toH K (n : ℝ) z0 (smoothNativeField K u) hvalue)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Uc huc U hU).mpr hlimu
  have hlv : Tendsto (fun N => nativeCompactCoreHessianMap K hnr z0 A hA hreg (c N))
      atTop (𝓝 (toH K (n : ℝ) z0 (smoothNativeField K (T u)) houtput)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Vc hvc V hV).mpr hlimv
  exact (nativeClosedConeHessian_isClosed K hnr z0 A hA hreg).mem_of_tendsto
    (hlu.prodMk_nhds hlv) (Eventually.of_forall fun N =>
      nativeCompactCoreGraphMap_mem_closedGraph K hnr z0 A hA hreg (c N))

#print axioms nativeBoundedSmooth_mem_minimal_graph
end KnotHolonomy.ContractRevision20261030.NativeBoundedSmoothMinimal
