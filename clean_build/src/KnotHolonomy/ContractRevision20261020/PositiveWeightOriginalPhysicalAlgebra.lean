import KnotHolonomy.ContractRevision20261020.PositiveWeightOriginalCoreSubmodules

/-!
Real algebra on the exact original completed Sobolev subtype, with a.e.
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

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (mu : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

def originalSobolevZero (degree k : ℕ) :
    ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨0, originalSobolevJetSet_zero E atlas J g mu Aref Dref degree k⟩

def originalSobolevAdd (degree k : ℕ)
    (v w : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨v.val + w.val,
    (originalSobolevSubmodule E atlas J g mu Aref Dref degree k).add_mem v.property w.property⟩

def originalSobolevSmul (degree k : ℕ) (c : ℝ)
    (v : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    ASDDomains.Sobolev E J atlas g mu Aref Dref degree k :=
  ⟨c • v.val,
    (originalSobolevSubmodule E atlas J g mu Aref Dref degree k).smul_mem c v.property⟩

theorem originalSobolevZero_value (degree k : ℕ) :
    (originalSobolevZero E atlas J g mu Aref Dref degree k).val = 0 := rfl

theorem originalSobolevAdd_value (degree k : ℕ)
    (v w : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    (originalSobolevAdd E atlas J g mu Aref Dref degree k v w).val = v.val + w.val := rfl

theorem originalSobolevSmul_value (degree k : ℕ) (c : ℝ)
    (v : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    (originalSobolevSmul E atlas J g mu Aref Dref degree k c v).val = c • v.val := rfl

theorem originalZeroJet_add (degree k : ℕ)
    (v w : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    ASDDomains.zeroJet E J atlas g mu Aref Dref degree k
      (originalSobolevAdd E atlas J g mu Aref Dref degree k v w) =
    ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v +
      ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w := rfl

theorem originalZeroJet_smul (degree k : ℕ) (c : ℝ)
    (v : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k) :
    ASDDomains.zeroJet E J atlas g mu Aref Dref degree k
      (originalSobolevSmul E atlas J g mu Aref Dref degree k c v) =
    c • ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v := rfl

theorem originalPhysicalRealization_zero (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ) :
    ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (originalSobolevZero E atlas J g mu Aref Dref degree k) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) (0 : ASDAdjoint.CovariantTensor E degree) =ᵐ[mu]
    (fun q => phi q • (0 : Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension)
      degree 0) 2 mu) q)
  rw [actualWeightedTensor_zero]
  filter_upwards [Lp.coeFn_zero
    (JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 mu] with q hq
  simpa only [Pi.zero_apply, hq, smul_zero]

/-- The original same-weight physical realization is additive on the
actual original completed carrier, as an a.e. tensor-coefficient statement. -/
theorem originalPhysicalRealization_add (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ)
    (v w : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k)
    (a b : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi v a)
    (hb : ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi w b) :
    ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (originalSobolevAdd E atlas J g mu Aref Dref degree k v w) (fun q => a q + b q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) (a + b) =ᵐ[mu]
    (fun q => phi q • ((ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v +
      ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w) q))
  rw [actualWeightedTensor_add]
  filter_upwards [ha, hb, Lp.coeFn_add
    (ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v)
    (ASDDomains.zeroJet E J atlas g mu Aref Dref degree k w)] with q haq hbq hq
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q +
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) b q = _
  rw [haq, hbq, hq]
  exact (smul_add _ _ _).symm

theorem originalPhysicalRealization_smul (degree k : ℕ)
    (phi : ASDGeometry.Complement G → ℝ) (c : ℝ)
    (v : ASDDomains.Sobolev E J atlas g mu Aref Dref degree k)
    (a : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi v a) :
    ASDDomains.PhysicalRealization E J atlas g mu Aref Dref degree k phi
      (originalSobolevSmul E atlas J g mu Aref Dref degree k c v) (fun q => c • a q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) (c • a) =ᵐ[mu]
    (fun q => phi q • ((c • ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v) q))
  rw [actualWeightedTensor_smul]
  filter_upwards [ha, Lp.coeFn_smul c
    (ASDDomains.zeroJet E J atlas g mu Aref Dref degree k v)] with q haq hq
  change c • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) a q = _
  rw [haq, hq]
  simp only [Pi.smul_apply, smul_smul]
  rw [mul_comm c]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
