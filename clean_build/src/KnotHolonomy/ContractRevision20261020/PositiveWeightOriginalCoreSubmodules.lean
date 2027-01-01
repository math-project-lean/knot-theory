import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetLinearity
import Mathlib.Topology.Algebra.Module.Basic

/-!
The literal original orbifold core is closed under addition and real scalar
multiplication, using all-order linearity of its actual covariant jets.
Its actual jet image, and then its literal closure, are packaged as submodules.
The carriers are equal to the original sets by definition, not replaced by spans.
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
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (mu : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- Addition retains all original smoothness, exact cover extension/deck
conditions and every finite L² jet condition of the two actual core tensors. -/
def originalOrbifoldCoreAdd (degree k : ℕ)
    (a b : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  refine ⟨⟨fun q => a.val.val q + b.val.val q,
    smoothTensor_add ASDAdjoint.AdjointModel a.val.val b.val.val
      a.val.property.1 b.val.property.1, ?_⟩,
    nativeOrbifoldSmoothTensor_add E atlas degree a.val.val b.val.val a.property b.property⟩
  intro j
  rw [weightedJet_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
    a.val.val b.val.val a.val.property.1 b.val.property.1 j.val]
  exact (a.val.property.2 j).add (b.val.property.2 j)

def originalOrbifoldCoreSmul (degree k : ℕ) (c : ℝ)
    (a : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  refine ⟨⟨fun q => c • a.val.val q,
    smoothTensor_smul ASDAdjoint.AdjointModel a.val.val a.val.property.1
      (fun _ => c) contMDiff_const, ?_⟩,
    nativeOrbifoldSmoothTensor_smul E atlas degree c a.val.val a.property⟩
  intro j
  rw [weightedJet_const_smul_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
    ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
    a.val.val a.val.property.1 c j.val]
  exact (a.val.property.2 j).const_smul c

theorem originalOrbifoldCoreAdd_value (degree k : ℕ)
    (a b : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    (originalOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b).val.val =
      fun q => a.val.val q + b.val.val q := rfl

theorem originalOrbifoldCoreSmul_value (degree k : ℕ) (c : ℝ)
    (a : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    (originalOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a).val.val =
      fun q => c • a.val.val q := rfl

/-- This equality is in the original finite L² jet product, and uses
exactly the original toLp map of those same tensor values. -/
theorem originalJetMap_add (degree k : ℕ)
    (a b : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (originalOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b) =
    ASDDomains.jetMap E J atlas g mu Aref Dref degree k a +
      ASDDomains.jetMap E J atlas g mu Aref Dref degree k b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  change ((originalOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun q => a.val.val q + b.val.val q) j.val) =
    (a.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j.val) +
    (b.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) b.val.val j.val)
  apply MemLp.toLp_congr _ ((a.val.property.2 j).add (b.val.property.2 j))
  exact Filter.Eventually.of_forall (congrFun
    (weightedJet_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
      a.val.val b.val.val a.val.property.1 b.val.property.1 j.val))

theorem originalJetMap_smul (degree k : ℕ) (c : ℝ)
    (a : ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (originalOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a) =
    c • ASDDomains.jetMap E J atlas g mu Aref Dref degree k a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  change ((originalOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun q => c • a.val.val q) j.val) =
    c • (a.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j.val)
  apply MemLp.toLp_congr _ ((a.val.property.2 j).const_smul c)
  exact Filter.Eventually.of_forall (congrFun
    (weightedJet_const_smul_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
      a.val.val a.val.property.1 c j.val))

/-- The carrier is the exact original jet image. Its submodule laws
are witnessed by the actual sums and scalar multiples constructed above. -/
def originalCoreJetSubmodule (degree k : ℕ) :
    Submodule ℝ (ASDDomains.JetSpace mu degree k) where
  carrier := Set.range (ASDDomains.jetMap E J atlas g mu Aref Dref degree k)
  zero_mem' := ⟨originalOrbifoldCoreZero E atlas J g mu Aref Dref degree k,
    originalJetMap_zero E atlas J g mu Aref Dref degree k⟩
  add_mem' := by
    rintro v w ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨originalOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b,
      originalJetMap_add E atlas J g mu Aref Dref degree k a b⟩
  smul_mem' := by
    rintro c v ⟨a, rfl⟩
    exact ⟨originalOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a,
      originalJetMap_smul E atlas J g mu Aref Dref degree k c a⟩

theorem originalCoreJetSubmodule_carrier (degree k : ℕ) :
    (originalCoreJetSubmodule E atlas J g mu Aref Dref degree k :
      Set (ASDDomains.JetSpace mu degree k)) =
    Set.range (ASDDomains.jetMap E J atlas g mu Aref Dref degree k) := rfl

/-- The closure submodule has exactly the already fixed original
SobolevJetSet as carrier, with no change to its completion or norm. -/
def originalSobolevSubmodule (degree k : ℕ) :
    Submodule ℝ (ASDDomains.JetSpace mu degree k) :=
  (originalCoreJetSubmodule E atlas J g mu Aref Dref degree k).topologicalClosure

theorem originalSobolevSubmodule_carrier (degree k : ℕ) :
    (originalSobolevSubmodule E atlas J g mu Aref Dref degree k :
      Set (ASDDomains.JetSpace mu degree k)) =
    ASDDomains.SobolevJetSet E J atlas g mu Aref Dref degree k := rfl

theorem originalSobolevSubmodule_isClosed (degree k : ℕ) :
    IsClosed (originalSobolevSubmodule E atlas J g mu Aref Dref degree k :
      Set (ASDDomains.JetSpace mu degree k)) := isClosed_closure

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
