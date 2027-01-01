import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorBound
import KnotHolonomy.ContractRevision20261020.NativeAdjointCoefficientCommutator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Global Hölder bounds for the literal original adjoint tensor commutator.
Its coefficient formula uses the same fixed model bracket at every point,
as proved by actual unitary conjugation. Therefore preferred-frame
measurability is not a premise of the product's measurability or Lp control.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators NNReal ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeAdjointCoefficientCommutator NativeMetricCoordinates

variable {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ ASDAdjoint.AdjointModel)

/-- The fixed coefficient expression of the same actual tensor bracket. -/
def nativeTensorCoefficientCommutator (p r : ℕ)
    (a : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin dim))
    (b : EuclideanSpace ℝ ((Fin r → Fin 4) × Fin dim)) :
    EuclideanSpace ℝ ((Fin (p+r) → Fin 4) × Fin dim) :=
  WithLp.toLp 2 fun index => modelCoefficientCommutator basis
    (fun out => a ((fun i => index.1 (Fin.castAdd r i)),out))
    (fun out => b ((fun i => index.1 (Fin.natAdd p i)),out)) index.2

theorem nativeTensorCoefficientCommutator_continuous (p r : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin 4) × Fin dim) =>
      nativeTensorCoefficientCommutator basis p r x.1 x.2) := by
  unfold nativeTensorCoefficientCommutator
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  have hleft : Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin 4) × Fin dim) =>
      fun out => x.1 ((fun i => index.1 (Fin.castAdd r i)),out)) := by fun_prop
  have hright : Continuous (fun x : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin dim) ×
      EuclideanSpace ℝ ((Fin r → Fin 4) × Fin dim) =>
      fun out => x.2 ((fun i => index.1 (Fin.natAdd p i)),out)) := by fun_prop
  have hbr := (modelCoefficientCommutator_continuous basis).comp (hleft.prodMk hright)
  exact (continuous_pi_iff.mp hbr) index.2

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

/-- This fixed coefficient formula is proved for the original tensors and
their original metric coordinates, at every original physical point. -/
theorem nativeTensorCommutator_coefficient_formula {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) :
    KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b) q =
    nativeTensorCoefficientCommutator ASDDomains.coefficientBasis p r
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q)
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient,
    CovariantWeakSobolev.weightedTensor,nativeTensorCoefficientCommutator,
    PiLp.toLp_apply,one_mul,nativeTensorCommutator_apply]
  exact congrFun (nativeMetricFiberCoefficient_commutator ASDDomains.coefficientBasis E J q
    (a q (fun i => metricFrame g q (index (Fin.castAdd r i))))
    (b q (fun i => metricFrame g q (index (Fin.natAdd p i))))) out

local instance nativeTensorCommutatorLpMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (mu : ASDGeometry.VolumeMeasure G)

theorem nativeTensorCommutator_aestronglyMeasurable {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (ha : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a) mu)
    (hb : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b) mu) :
    AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (nativeTensorCommutator E a b)) mu := by
  have heq : KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b) = fun q =>
      nativeTensorCoefficientCommutator ASDDomains.coefficientBasis p r
        (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q)
        (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q) := by
    funext q
    exact nativeTensorCommutator_coefficient_formula E J g a b q
  rw [heq]
  exact Continuous.comp_aestronglyMeasurable₂
    (nativeTensorCoefficientCommutator_continuous ASDDomains.coefficientBasis p r) ha hb

/-- Any genuine Hölder triple may be used on the actual global measure;
in particular this includes L4 times L4 and L2 times Linfinity into L2. -/
theorem nativeTensorCommutator_eLpNorm_bound {p r : ℕ} {s t z : ℝ≥0∞}
    [ENNReal.HolderTriple s t z]
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (ha : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a) mu)
    (hb : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b) mu) :
    eLpNorm (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b)) z mu ≤
      2 * eLpNorm (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a)
        s mu * eLpNorm (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b)
          t mu := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := s) (q := t) (r := z)
    (nativeTensorCoefficientCommutator ASDDomains.coefficientBasis p r) (2 : ℝ≥0)
    (nativeTensorCoefficientCommutator_continuous ASDDomains.coefficientBasis p r) ha hb
    (Eventually.of_forall (fun q => by
      rw [← nativeTensorCommutator_coefficient_formula E J g a b q]
      exact nativeTensorCommutator_coefficient_norm_bound E J g a b q))
  simpa only [← nativeTensorCommutator_coefficient_formula,ENNReal.coe_ofNat] using h

theorem nativeTensorCommutator_memLp {p r : ℕ} {s t z : ℝ≥0∞}
    [ENNReal.HolderTriple s t z]
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (ha : MemLp
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a) s mu)
    (hb : MemLp
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b) t mu) :
    MemLp (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b)) z mu := by
  apply lt_of_le_of_lt (nativeTensorCommutator_eLpNorm_bound E J g mu (s := s) (t := t) (z := z) a b
    ha.aestronglyMeasurable hb.aestronglyMeasurable)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ha.eLpNorm_lt_top)
    hb.eLpNorm_lt_top

theorem nativeTensorCommutator_memLp_two_of_four {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (ha : MemLp
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a) 4 mu)
    (hb : MemLp
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b) 4 mu) :
    MemLp (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeTensorCommutator E a b)) 2 mu := by
  letI : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),ENNReal.coe_ofNat] using h⟩
  exact nativeTensorCommutator_memLp E J g mu a b ha hb

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
