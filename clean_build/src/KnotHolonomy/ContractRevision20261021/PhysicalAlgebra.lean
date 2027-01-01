import KnotHolonomy.ContractRevision20261021.CoreSubmodules

/-!
Real algebra on the exact E21 completed Sobolev subtype, with a.e.
linearity of its physical representatives for the same arbitrary weight phi.
No pointwise representative of an Lp sum is assumed to equal a pointwise sum;
the genuine Lp a.e. equations are used throughout.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (mu : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

def revisedSobolevZero (degree k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨0, revisedSobolevJetSet_zero E atlas J g mu Aref Dref degree k⟩

def revisedSobolevAdd (degree k : ℕ)
    (v w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨v.val + w.val,
    (revisedSobolevSubmodule E atlas J g mu Aref Dref degree k).add_mem v.property w.property⟩

def revisedSobolevSmul (degree k : ℕ) (c : ℝ)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨c • v.val,
    (revisedSobolevSubmodule E atlas J g mu Aref Dref degree k).smul_mem c v.property⟩

theorem revisedSobolevZero_value (degree k : ℕ) :
    (revisedSobolevZero E atlas J g mu Aref Dref degree k).val = 0 := rfl

theorem revisedSobolevAdd_value (degree k : ℕ)
    (v w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    (revisedSobolevAdd E atlas J g mu Aref Dref degree k v w).val = v.val + w.val := rfl

theorem revisedSobolevSmul_value (degree k : ℕ) (c : ℝ)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    (revisedSobolevSmul E atlas J g mu Aref Dref degree k c v).val = c • v.val := rfl

theorem revisedZeroJet_add (degree k : ℕ)
    (v w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k
      (revisedSobolevAdd E atlas J g mu Aref Dref degree k v w) =
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v +
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w := rfl

theorem revisedZeroJet_smul (degree k : ℕ) (c : ℝ)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k
      (revisedSobolevSmul E atlas J g mu Aref Dref degree k c v) =
    c • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v := rfl

theorem revisedPhysicalRealization_zero (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (revisedSobolevZero E atlas J g mu Aref Dref degree k) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor E degree) =ᵐ[mu]
    (fun q => phi q • (0 : Lp (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
      degree 0) 2 mu) q)
  rw [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_zero]
  filter_upwards [Lp.coeFn_zero
    (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) degree 0) 2 mu] with q hq
  simpa only [Pi.zero_apply, hq, smul_zero]

/-- The original same-weight physical realization is additive on the
actual original completed carrier, as an a.e. tensor-coefficient statement. -/
theorem revisedPhysicalRealization_add (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ)
    (v w : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k)
    (a b : ASDAdjoint.CovariantTensor E degree)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi v a)
    (hb : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi w b) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (revisedSobolevAdd E atlas J g mu Aref Dref degree k v w) (fun q => a q + b q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a + b) =ᵐ[mu]
    (fun q => phi q • ((KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v +
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w) q))
  rw [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_add]
  filter_upwards [ha, hb, Lp.coeFn_add
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v)
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w)] with q haq hbq hq
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a q +
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b q = _
  rw [haq, hbq, hq]
  exact (smul_add _ _ _).symm

theorem revisedPhysicalRealization_smul (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ) (c : ℝ)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref Dref degree k)
    (a : ASDAdjoint.CovariantTensor E degree)
    (ha : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi v a) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (revisedSobolevSmul E atlas J g mu Aref Dref degree k c v) (fun q => c • a q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (c • a) =ᵐ[mu]
    (fun q => phi q • ((c • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v) q))
  rw [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_smul]
  filter_upwards [ha, Lp.coeFn_smul c
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v)] with q haq hq
  change c • KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a q = _
  rw [haq, hq]
  simp only [Pi.smul_apply, smul_smul]
  rw [mul_comm c]


#print axioms revisedSobolevZero_value
#print axioms revisedSobolevAdd_value
#print axioms revisedSobolevSmul_value
#print axioms revisedZeroJet_add
#print axioms revisedZeroJet_smul
#print axioms revisedPhysicalRealization_zero
#print axioms revisedPhysicalRealization_add
#print axioms revisedPhysicalRealization_smul

end KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
