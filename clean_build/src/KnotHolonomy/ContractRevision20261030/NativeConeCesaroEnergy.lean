import KnotHolonomy.ContractRevision20261030.NativeTubeCesaroGradient
import KnotHolonomy.ContractRevision20261020.NativeTubePhysicalIntegral

/-!
The actual original Hessian cutoff error has vanishing L2 energy in the
unchanged patched-cone measure.  The only bound on u is an ordinary
physical coefficient bound, supplied for original curvature core slices
by ActualElectricCoreSliceBound.  All constants are for the SAME fixed
geometry and nu; this file asserts no uniform Fredholm constant.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261030.NativeConeCesaroEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.NativeTubeCesaroCutoff
open KnotHolonomy.ContractRevision20261030.NativeConeCesaroCore
open KnotHolonomy.ContractRevision20261030.NativeConeCutoffCommutator
open KnotHolonomy.ContractRevision20261030.NativeTubeCesaroGradient

theorem tubeCartesianBase_subset_compactBall (r : ℝ) :
    tubeCartesianBase r ⊆ Metric.closedBall (0 : R3) (Real.pi + |r| + 1) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Real.pi+|r|+1)).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := abs_le.mpr ⟨hx.1.1.le,hx.1.2⟩
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg r]
  · have h := PiLp.norm_apply_le (tubeBaseNormalCoordinates x) j
    change ‖x j.succ‖ ≤ Real.pi+|r|+1
    have hh : ‖x j.succ‖ < r := lt_of_le_of_lt h hx.2
    linarith [le_abs_self r,Real.pi_pos]

theorem nativeTubeCesaroCutoff_base_lintegral_tendsto_zero {R : ℝ} (hR : 0 < R)
    (r : ℝ) :
    Tendsto (fun N => ∫⁻ x in tubeCartesianBase r,
      ‖fderiv ℝ (nativeTubeCesaroCutoff R N) x‖ₑ^2) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds
    (nativeTubeCesaroCutoff_compact_lintegral_tendsto_zero hR
      (Metric.closedBall (0 : R3) (Real.pi+|r|+1)) (isCompact_closedBall _ _)) (fun _ => zero_le)
  intro N
  exact lintegral_mono_set (tubeCartesianBase_subset_compactBall r)

theorem nativeTubeConeCartesianDensity_uniform_upper (K : Representative)
    {nu : ℝ} (hnu : 0 < nu) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ x : R3, nativeTubeConeCartesianDensity K nu x ≤ D := by
  obtain ⟨B,hB⟩ := tubeLongitudinalSpeed_uniform_upper K
  exact ⟨ENNReal.ofReal (B/nu),ENNReal.ofReal_lt_top,fun x =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB _) hnu.le)⟩

def nativeConeCesaroErrorCoordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (N : ℕ) : Complement K → RealForm :=
  fieldCoordinates K nu z0
    (smoothNativeField K (nativeConeCutoffHessianError K hnu z0 A hA hreg
      (nativeConeCesaroCutoff K N) (nativeConeCesaroCutoff_contMDiff K N) u))

theorem nativeConeCesaroErrorCoordinates_continuous (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (N : ℕ) :
    Continuous (nativeConeCesaroErrorCoordinates K hnu z0 A hA hreg u N) :=
  smoothNativeField_coordinates_continuous K hnu z0 _

theorem nativeConeCesaroErrorCoordinates_zero_off_inner (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (N : ℕ) (p : Complement K)
    (hp : p ∉ complementTubeBall K (innerRadius K)) :
    nativeConeCesaroErrorCoordinates K hnu z0 A hA hreg u N p = 0 := by
  unfold nativeConeCesaroErrorCoordinates fieldCoordinates
  rw [nativeConeCesaroHessianError_zero_off_inner K hnu z0 A hA hreg u N p hp]
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

/-- Vanishing of the literal original B error in original physical
measure.  The proof integrates its already established pointwise
commutator bound through the genuine finite cover. -/
theorem nativeConeCesaroErrorCoordinates_energy_tendsto_zero (K : Representative)
    (n : ℕ) (hn : 0 < n) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ p : Complement K, ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) p‖ ≤ B) :
    Tendsto (fun N => ∫⁻ p, ‖nativeConeCesaroErrorCoordinates K
      (nu := (n : ℝ)) (by exact_mod_cast hn.ne') z0 A hA hreg u N p‖ₑ^2
        ∂patchedConeMeasure K (n : ℝ)) atTop (𝓝 0) := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let F := nativeConeCesaroErrorCoordinates K hnr.ne' z0 A hA hreg u
  let T := complementTubeBall K (innerRadius K)
  have hRt : innerRadius K ≤ tubeRadius K :=
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hT : MeasurableSet T := (complementTubeBall_isOpen K hRt).measurableSet
  have hF (N : ℕ) : Measurable (F N) :=
    (nativeConeCesaroErrorCoordinates_continuous K hnr.ne' z0 A hA hreg u N).measurable
  have he (N : ℕ) : (∫⁻ p, ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ)) =
      ∫⁻ p in T, ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ) := by
    have hh : (fun p => ‖F N p‖ₑ^2) = T.indicator (fun p => ‖F N p‖ₑ^2) := by
      funext p
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        have hz := nativeConeCesaroErrorCoordinates_zero_off_inner K hnr.ne' z0 A hA hreg u N p hp
        change F N p = 0 at hz
        change ‖F N p‖ₑ^2 = 0
        rw [hz,← ofReal_norm,norm_zero,ENNReal.ofReal_zero,zero_pow (by decide)]
    calc
      _ = ∫⁻ p, T.indicator (fun p => ‖F N p‖ₑ^2) p ∂patchedConeMeasure K (n : ℝ) :=
        congrArg (lintegral (patchedConeMeasure K (n : ℝ))) hh
      _ = _ := lintegral_indicator hT _
  obtain ⟨D,hD,hden⟩ := nativeTubeConeCartesianDensity_uniform_upper K hnr
  let C : ℝ≥0∞ := D * (ENNReal.ofReal (2*B))^2
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hpoint (N : ℕ) :
      (fun x => nativeTubeConeCartesianDensity K (n : ℝ) x *
        nativeTubePulledScalar K (fun p => ‖F N p‖ₑ^2) (nativeTubeCartesianCover n x)) ≤ᵐ[
        volume.restrict (tubeCartesianBase (innerRadius K))]
      (fun x => C * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2) := by
    filter_upwards [ae_restrict_mem (tubeCartesianBase_measurableSet (innerRadius K)),
      ae_restrict_of_ae nativeTubeNormal_ne_zero_ae] with x hx hnormal
    let q : nativeTubeSourceOpen K := ⟨tubeCartesianSource x,⟨hx.2.trans_le hRt,hnormal⟩⟩
    have hp : tubeSphereParameter K (nativeTubeCartesianCover n x) =
        (nativeTubeCoveredParam K n q : S3) := by
      change tubeMap K (tubeCartesianSource (nativeTubeCartesianCover n x)) =
        tubeMap K (tubeSourceCover n (tubeCartesianSource x))
      rw [nativeTubeCartesianCover_source]
    rw [nativeTubePulledScalar,hp,complementExtendZero_coe]
    have hnorm : ‖F N (nativeTubeCoveredParam K n q)‖ ≤
        (2*B) * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ := by
      calc
        _ ≤ 2 * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ *
            ‖fieldCoordinates K (n : ℝ) z0 (smoothNativeField K u) (nativeTubeCoveredParam K n q)‖ :=
          nativeConeCesaroHessianError_norm_le K hn.ne' z0 A hA hreg u N q hx.2 x rfl
        _ ≤ 2 * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ * B :=
          mul_le_mul_of_nonneg_left (hbound _) (by positivity)
        _ = _ := by ring
    have henergy : ‖F N (nativeTubeCoveredParam K n q)‖ₑ^2 ≤
        (ENNReal.ofReal (2*B))^2 *
          ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2 := by
      have h := ENNReal.ofReal_le_ofReal hnorm
      rw [ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm] at h
      simpa only [mul_pow] using ENNReal.pow_le_pow_left (n := 2) h
    calc
      _ ≤ D * ((ENNReal.ofReal (2*B))^2 *
          ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2) :=
        mul_le_mul (hden x) henergy zero_le zero_le
      _ = _ := by dsimp only [C]; rw [mul_assoc]
  have hlim' : Tendsto (fun N => C * ∫⁻ x in tubeCartesianBase (innerRadius K),
      ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h := ENNReal.Tendsto.const_mul
      (nativeTubeCesaroCutoff_base_lintegral_tendsto_zero
        (nativeConeCesaroBaseRadius_pos K) (innerRadius K)) (a := C) (Or.inr hC.ne)
    simpa only [mul_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds hlim' (fun _ => zero_le)
  intro N
  change (∫⁻ p, ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ)) ≤
    C * ∫⁻ x in tubeCartesianBase (innerRadius K),
      ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2
  rw [he N]
  change (∫⁻ p in complementTubeBall K (innerRadius K),
      ‖F N p‖ₑ^2 ∂patchedConeMeasure K (n : ℝ)) ≤ _
  rw [← nativeTubePhysical_lintegral_cover K n hn (innerRadius K) le_rfl
    (fun p => ‖F N p‖ₑ^2) ((hF N).enorm.pow_const 2)]
  calc
    _ ≤ ∫⁻ x in tubeCartesianBase (innerRadius K),
        C * ‖fderiv ℝ (nativeTubeCesaroCutoff (nativeConeCesaroBaseRadius K) N) x‖ₑ^2 :=
      lintegral_mono_ae (hpoint N)
    _ = _ := lintegral_const_mul' _ _ hC.ne

#print axioms nativeConeCesaroErrorCoordinates_energy_tendsto_zero
end KnotHolonomy.ContractRevision20261030.NativeConeCesaroEnergy
