import KnotHolonomy.ContractRevision20261021.NativeJetLinearity
import KnotHolonomy.ContractRevision20261021.ASDDomains
import Mathlib.Topology.Algebra.Module.Basic

/-!
The literal revised orbifold core is closed under addition and real scalar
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

namespace KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.NativeJetLinearity
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (mu : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- The actual original core is inhabited by its actual zero tensor at every
jet order, including all the original orbifold extension conditions. -/
def revisedOrbifoldCoreZero (degree k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  refine ⟨⟨0, smoothTensor_zero ASDAdjoint.AdjointModel degree, ?_⟩,
    nativeOrbifoldSmoothTensor_zero E atlas degree⟩
  intro j
  rw [KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_zero]
  exact MemLp.zero

theorem revisedOrbifoldCoreZero_value (degree k : ℕ) :
    (revisedOrbifoldCoreZero E atlas J g mu Aref Dref degree k).val.val = 0 := rfl

theorem revisedJetMap_zero (degree k : ℕ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (revisedOrbifoldCoreZero E atlas J g mu Aref Dref degree k) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  simp [KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap, KnotHolonomy.ContractRevision20261021.CovariantSobolev.jetLpMap, revisedOrbifoldCoreZero, KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_zero]


theorem revisedSobolevJetSet_zero (degree k : ℕ) :
    (0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k) ∈
      KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet E J atlas g mu Aref Dref degree k := by
  apply subset_closure
  exact ⟨revisedOrbifoldCoreZero E atlas J g mu Aref Dref degree k,
    revisedJetMap_zero E atlas J g mu Aref Dref degree k⟩

/-- Addition retains all original smoothness, exact cover extension/deck
conditions and every finite L² jet condition of the two actual core tensors. -/
def revisedOrbifoldCoreAdd (degree k : ℕ)
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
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
  rw [KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
    a.val.val b.val.val a.val.property.1 b.val.property.1 j.val]
  exact (a.val.property.2 j).add (b.val.property.2 j)

def revisedOrbifoldCoreSmul (degree k : ℕ) (c : ℝ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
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
  rw [KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_const_smul_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
    a.val.val a.val.property.1 c j.val]
  exact (a.val.property.2 j).const_smul c

theorem revisedOrbifoldCoreAdd_value (degree k : ℕ)
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    (revisedOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b).val.val =
      fun q => a.val.val q + b.val.val q := rfl

theorem revisedOrbifoldCoreSmul_value (degree k : ℕ) (c : ℝ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    (revisedOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a).val.val =
      fun q => c • a.val.val q := rfl

/-- This equality is in the revised finite L² jet product, and uses
exactly the revised toLp map of those same tensor values. -/
theorem revisedJetMap_add (degree k : ℕ)
    (a b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (revisedOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b) =
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k a +
      KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  change ((revisedOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (fun q => a.val.val q + b.val.val q) j.val) =
    (a.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j.val) +
    (b.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) b.val.val j.val)
  apply MemLp.toLp_congr _ ((a.val.property.2 j).add (b.val.property.2 j))
  exact Filter.Eventually.of_forall (congrFun
    (KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_add_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
      a.val.val b.val.val a.val.property.1 b.val.property.1 j.val))

theorem revisedJetMap_smul (degree k : ℕ) (c : ℝ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (revisedOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a) =
    c • KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  change ((revisedOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a).val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (fun q => c • a.val.val q) j.val) =
    c • (a.val.property.2 j).toLp
      (weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j.val)
  apply MemLp.toLp_congr _ ((a.val.property.2 j).const_smul c)
  exact Filter.Eventually.of_forall (congrFun
    (KnotHolonomy.ContractRevision20261021.NativeJetLinearity.weightedJet_const_smul_of_smoothTensor ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) Dref.property.1
      a.val.val a.val.property.1 c j.val))

/-- The carrier is the exact original jet image. Its submodule laws
are witnessed by the actual sums and scalar multiples constructed above. -/
def revisedCoreJetSubmodule (degree k : ℕ) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k) where
  carrier := Set.range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k)
  zero_mem' := ⟨revisedOrbifoldCoreZero E atlas J g mu Aref Dref degree k,
    revisedJetMap_zero E atlas J g mu Aref Dref degree k⟩
  add_mem' := by
    rintro v w ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨revisedOrbifoldCoreAdd E atlas J g mu Aref Dref degree k a b,
      revisedJetMap_add E atlas J g mu Aref Dref degree k a b⟩
  smul_mem' := by
    rintro c v ⟨a, rfl⟩
    exact ⟨revisedOrbifoldCoreSmul E atlas J g mu Aref Dref degree k c a,
      revisedJetMap_smul E atlas J g mu Aref Dref degree k c a⟩

theorem revisedCoreJetSubmodule_carrier (degree k : ℕ) :
    (revisedCoreJetSubmodule E atlas J g mu Aref Dref degree k :
      Set (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k)) =
    Set.range (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref Dref degree k) := rfl

/-- The closure submodule has exactly the already fixed E21
SobolevJetSet as carrier, with no change to its completion or norm. -/
def revisedSobolevSubmodule (degree k : ℕ) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k) :=
  (revisedCoreJetSubmodule E atlas J g mu Aref Dref degree k).topologicalClosure

theorem revisedSobolevSubmodule_carrier (degree k : ℕ) :
    (revisedSobolevSubmodule E atlas J g mu Aref Dref degree k :
      Set (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k)) =
    KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet E J atlas g mu Aref Dref degree k := rfl

theorem revisedSobolevSubmodule_isClosed (degree k : ℕ) :
    IsClosed (revisedSobolevSubmodule E atlas J g mu Aref Dref degree k :
      Set (KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu degree k)) := isClosed_closure

#print axioms revisedOrbifoldCoreZero
#print axioms revisedJetMap_zero
#print axioms revisedOrbifoldCoreAdd
#print axioms revisedOrbifoldCoreSmul
#print axioms revisedJetMap_add
#print axioms revisedJetMap_smul
#print axioms revisedCoreJetSubmodule_carrier
#print axioms revisedSobolevSubmodule_carrier
#print axioms revisedSobolevSubmodule_isClosed

end KnotHolonomy.ContractRevision20261021.CoreSubmodules
