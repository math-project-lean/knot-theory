import CT01SigmaEulerMVLinear
import CT01ActualIntegralWToClosedH2

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option maxHeartbeats 0
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 CT01CurrentActualAmbientOpenCover
open Geometry.GP03.OriginalEulerRanks

namespace P031CT03Pieces

/-- A strong deformation core gives its literal inclusion as a homotopy equivalence. -/
def strongCoreEquiv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (hi : CT01AmbientSmallSignedClock.StrongCore i) :
    ContinuousMap.HomotopyEquiv A B := by
  let r := Classical.choose hi
  let H := Classical.choose (Classical.choose_spec hi)
  have hs := Classical.choose_spec (Classical.choose_spec hi)
  exact
    { toFun := i
      invFun := r
      left_inv := by
        have h : r.comp i = ContinuousMap.id A := by
          ext a
          exact hs.1 a
        rw [h]
      right_inv := by
        let h : ContinuousMap.Homotopy (ContinuousMap.id B) (i.comp r) :=
          { toContinuousMap := H
            map_zero_left := hs.2.1
            map_one_left := hs.2.2.1 }
        exact ⟨h.symm⟩ }

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- The original W, with the exact CT01 inclusion, is the retained open's core. -/
def retainedEquiv :
    letI := actualAmbientTopology x d G
    ContinuousMap.HomotopyEquiv (GlobalBlowup d.disk) (ambientRetainedOpen x d G) := by
  letI := actualAmbientTopology x d G
  exact strongCoreEquiv (CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G)
    (actual_CT01Data x d G).originalW.1

/-- The actual fixed-clock seam gives the two original S3 components of the overlap. -/
def overlapEquiv :
    letI := actualAmbientTopology x d G
    ContinuousMap.HomotopyEquiv (UnitS3 ⊕ UnitS3)
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  let i := CT01CurrentAmbientOverlapProjectionV4.ct01CurrentAmbientCompactSeamIntoOverlap x d G K.clock
  let a := CT01CurrentFixedClockSeamHomeomorph.ct01_actual_compact_seam_homeomorph x d G K.clock
  let e := strongCoreEquiv i K.ambient.2.2.1.2.2
  let order := Homeomorph.setCongr
    (Set.inter_comm (ambientCapsOpen x d G) (ambientRetainedOpen x d G))
  exact a.toHomotopyEquiv.trans (e.trans order.toHomotopyEquiv)

/-- The all-degree rational isomorphism is induced by the literal retained inclusion. -/
def retainedHCiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    HC (GlobalBlowup d.disk) m ≅ HC (ambientRetainedOpen x d G) m := by
  letI := actualAmbientTopology x d G
  exact (retainedEquiv x d G).singularHomologyIso rationalCoefficient m

/-- The all-degree rational overlap isomorphism uses the actual CT01 clock. -/
def overlapHCiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    HC (UnitS3 ⊕ UnitS3) m ≅
      HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m := by
  letI := actualAmbientTopology x d G
  exact (overlapEquiv x d G).singularHomologyIso rationalCoefficient m

/-- The cap chart is exactly the original two open Euclidean balls. -/
def capsHCiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    HC (ambientCapsOpen x d G) m ≅
      HC ((Metric.ball (0 : E4) 1) ⊕ (Metric.ball (0 : E4) 1)) m := by
  letI := actualAmbientTopology x d G
  exact (HFun m).mapIso
    (TopCat.isoOfHomeo (CT01CurrentAmbientCapsOpenSDRV2.ct01CurrentCapsOpenChart x d G).symm)

theorem retainedHCiso_hom (m : ℕ) :
    letI := actualAmbientTopology x d G
    (retainedHCiso x d G m).hom = hmap m
      (CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G) := by
  letI := actualAmbientTopology x d G
  exact (retainedEquiv x d G).singularHomologyIso_hom rationalCoefficient m

#print axioms retainedEquiv
#print axioms overlapEquiv
#print axioms retainedHCiso
end P031CT03Pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
