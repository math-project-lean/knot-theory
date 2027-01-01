import P053NativeChartMeasure
import GeometryStageInstances

/-! A compact native test controls the support of a mixed physical pairing,
even when the other section is a whole-space core element.  This gives the
literal same-measure chart integral needed for actual G04 duality. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P053.RawMixedChartPairing

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
 theorem zero_right_of_self_zero (P : E → E → ℝ)
    (hcomm : ∀ a b, P a b = P b a)
    (hadd : ∀ a b c, P (a+b) c = P a c + P b c)
    (hsmul : ∀ r a b, P (r • a) b = r * P a b)
    (hpos : ∀ a, 0 ≤ P a a) (a b : E) (hb : P b b = 0) : P a b = 0 := by
  have harr (x y z : E) : P x (y+z) = P x y + P x z := by
    rw [hcomm x (y+z),hadd,hcomm y x,hcomm z x]
  have hsrr (r : ℝ) (x y : E) : P x (r • y) = r * P x y := by
    rw [hcomm x (r • y),hsmul,hcomm y x]
  by_contra h
  let r := -(P a a+1)/(2*P a b)
  have hr : r*(2*P a b) = -(P a a+1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  have hp := hpos (a+r • b)
  rw [hadd,hsmul,harr,harr,hsrr,hsrr,hb,hcomm b a] at hp
  nlinarith
end Algebra

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (Rq : NativeOrderedTensorData A V B q)
  (L : RawAtlasScalarDescent.LiftComplete A)
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (mu : Measure M) [IsFiniteMeasureOnCompacts mu]
local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport
local instance mixedCoreAdd : AddCommGroup Core :=
  P038.StageInstances.linearCoreAddGroup Rq.toNativeLinearTransport
local notation "F" => RawAtlasScalarDescent.globalJetPairingField (R := Rq) L C g hC hΓ hCov m mu

 theorem field_zero_of_self_zero (a b : Core) (p : M) (hb : F b b p = 0) : F a b p = 0 :=
  zero_right_of_self_zero (fun x y : Core => F x y p)
    (fun x y => congrFun (RawAtlasScalarDescent.globalJetPairingField_comm L C g hC hΓ hCov m mu x y) p)
    (fun x y z => congrFun (RawAtlasScalarDescent.globalJetPairingField_add L C g hC hΓ hCov m mu x y z) p)
    (fun r x y => congrFun (RawAtlasScalarDescent.globalJetPairingField_smul L C g hC hΓ hCov m mu r x y) p)
    (fun x => RawAtlasScalarDescent.globalJetPairingField_nonneg L C g hC hΓ hCov m mu x p) a b hb

variable (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)

include hK hKU in
 theorem mixed_field_support (a : Core) (b : P038.RawChartCore.Stage Rq i K) :
    tsupport (F a b.val) ⊆ A.projection i '' K := by
  have hdiag := NativeChartMeasure.stage_global_energy_support Rq L C g hC hΓ hCov m mu i K hK hKU b
  apply closure_minimal _ (hK.image_of_continuousOn ((A.projection_continuous i).mono hKU)).isClosed
  intro p hp
  by_contra hn
  apply hp
  apply field_zero_of_self_zero Rq L C g hC hΓ hCov m mu a b.val p
  exact image_eq_zero_of_notMem_tsupport (fun hh => hn (hdiag hh))

include hK hKU in
 theorem global_mixed_eq_chart
    (rho : A.Model → ℝ) (hrho : ContinuousOn rho (A.domain i))
    (hrho0 : ∀ z ∈ A.domain i, 0 ≤ rho z)
    (hmap : Measure.map (A.projection i) (NativeChartMeasure.coordinateMeasure A i rho) =
      mu.restrict (A.projection i '' A.domain i))
    (a : Core) (b : P038.RawChartCore.Stage Rq i K) :
    (RawAtlasScalarDescent.globalFiniteJetPreInner (R := Rq) L C g hC hΓ hCov m mu).inner a b.val =
      ∫ z in A.domain i, rho z * nativeJetPairing C g a b.val m i z := by
  have hsupport := mixed_field_support Rq L C g hC hΓ hCov m mu i K hK hKU a b
  have hzero (p : M) (hp : p ∉ A.projection i '' A.domain i) : F a b.val p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hp ((Set.image_mono hKU) (hsupport hh)))
  change (∫ p, F a b.val p ∂mu) = _
  calc
    _ = ∫ p in A.projection i '' A.domain i, F a b.val p ∂mu :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ z in A.domain i, rho z * F a b.val (A.projection i z) :=
      NativeChartMeasure.integral_of_pushforward A i mu rho hrho hrho0 hmap (F a b.val)
        (RawAtlasScalarDescent.globalJetPairingField_spec L C g hC hΓ hCov m mu a b.val).1
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (A.domain_open i).measurableSet] with z hz
      exact congrArg (fun t => rho z * t)
        (RawAtlasScalarDescent.globalJetPairingField_read L C g hC hΓ hCov m mu a b.val i z hz)

#print axioms field_zero_of_self_zero
#print axioms mixed_field_support
#print axioms global_mixed_eq_chart
end P053.RawMixedChartPairing
