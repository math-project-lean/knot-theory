import KnotHolonomy.ContractRevision20261109.SourceCapTerminalFilledHomotopy
import KnotHolonomy.ContractRevision20261109.SourceCurtainBaseRetraction
import KnotHolonomy.ContractRevision20261109.SourceCurtainFilledOpenCover

/-!
The actual whole-curtain neighborhood V in the SAME original filled cap
strongly deforms to its SAME original axis. All base-homotopy hypotheses
are supplied internally. No continuous lift, retraction, or inverse model
is introduced as a final input assumption.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapNormalCharts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapTerminalLiftData SourceCapTerminalFilledHomotopy
open SourceCurtainPolarNeighborhood SourceCurtainFilledOpenCover
open SourceCurtainBaseHomotopy SourceCurtainBaseRetraction
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def curtainTerminalData : TerminalData x d n (curtainFilledNeighborhood x d n) where
  initial := ⟨Subtype.val,continuous_subtype_val⟩
  base := ⟨fun q => (curtainBaseHomotopy x d (q.1,curtainFilledBase x d n q.2)).val,
    continuous_subtype_val.comp ((curtainBaseHomotopy x d).continuous.comp
      (continuous_fst.prodMk ((curtainFilledBase x d n).continuous.comp continuous_snd)))⟩
  zero a := by
    change (curtainBaseHomotopy x d (0,curtainFilledBase x d n a)).val=
      capBranchedProjection x d n a.val
    exact congrArg (fun y : curtainBallNeighborhood x d => y.val)
      (curtainBaseHomotopy_zero x d (curtainFilledBase x d n a))
  complement t a ht ha := by
    apply curtainBaseHomotopy_complement x d t ht (curtainFilledBase x d n a)
    obtain ⟨e,he⟩ := ha
    change (capBranchedProjection x d n a.val).val∉sourceCapDivisor x d
    change capCoverInclusion x d n e=a.val at he
    rw [←he]
    exact (capCyclicCoverProjection x d n e).property
  axis_fixed t a p hp := by
    change a.val=capBranchInclusion x d n p at hp
    have ha : (curtainFilledBase x d n a).val.val∈sourceCapDivisor x d := by
      change (capBranchedProjection x d n a.val).val∈sourceCapDivisor x d
      rw [hp,capBranchedProjection_axis]
      exact ⟨p,rfl⟩
    change (curtainBaseHomotopy x d (t,curtainFilledBase x d n a)).val=capAxisPointInBall x d p
    rw [curtainBaseHomotopy_fixed_divisor x d t _ ha]
    exact congrArg (capBranchedProjection x d n) hp
  terminal a := curtainBaseHomotopy_endpoint_divisor x d (curtainFilledBase x d n a)

theorem curtainTerminal_mem (q : unitInterval×curtainFilledNeighborhood x d n) :
    terminalFilledHomotopy x d n (curtainTerminalData x d n) q∈curtainFilledNeighborhood x d n := by
  change capBranchedProjection x d n
    (terminalFilledHomotopy x d n (curtainTerminalData x d n) q)∈curtainBallNeighborhood x d
  rw [terminalFilledHomotopy_projection]
  exact (curtainBaseHomotopy x d (q.1,curtainFilledBase x d n q.2)).property

def curtainFilledContraction (hn : 0<n) :
    C(unitInterval×curtainFilledNeighborhood x d n,curtainFilledNeighborhood x d n) where
  toFun q := ⟨terminalFilledMap x d n (curtainTerminalData x d n) hn q,curtainTerminal_mem x d n q⟩
  continuous_toFun := (terminalFilledMap x d n (curtainTerminalData x d n) hn).continuous.subtype_mk _

def curtainFilledRetraction : C(curtainFilledNeighborhood x d n,CapSurface x) :=
  ⟨terminalAxisParameter x d n (curtainTerminalData x d n),
    terminalAxisParameter_continuous x d n (curtainTerminalData x d n)⟩

theorem curtainFilledRetraction_base (a : curtainFilledNeighborhood x d n) :
    curtainFilledRetraction x d n a=curtainEndpointParameter x d (curtainFilledBase x d n a) := rfl

theorem curtainFilledContraction_zero (hn : 0<n) (a : curtainFilledNeighborhood x d n) :
    curtainFilledContraction x d n hn (0,a)=a := by
  apply Subtype.ext
  exact terminalFilledHomotopy_zero x d n (curtainTerminalData x d n) a

theorem curtainFilledContraction_one (hn : 0<n) (a : curtainFilledNeighborhood x d n) :
    curtainFilledContraction x d n hn (1,a)=
      curtainAxisInNeighborhood x d n hn (curtainFilledRetraction x d n a) := by
  apply Subtype.ext
  exact terminalFilledHomotopy_one x d n (curtainTerminalData x d n) a

theorem curtainFilledRetraction_axis (hn : 0<n) (p : CapSurface x) :
    curtainFilledRetraction x d n (curtainAxisInNeighborhood x d n hn p)=p := by
  rw [curtainFilledRetraction_base]
  apply curtainEndpointParameter_axis x d p
  rfl

theorem curtainFilledContraction_axis (hn : 0<n) (t : unitInterval) (p : CapSurface x) :
    curtainFilledContraction x d n hn (t,curtainAxisInNeighborhood x d n hn p)=
      curtainAxisInNeighborhood x d n hn p := by
  apply Subtype.ext
  exact terminalFilledHomotopy_axis x d n (curtainTerminalData x d n)
    t (curtainAxisInNeighborhood x d n hn p) p rfl

theorem curtainFilledContraction_projection (hn : 0<n)
    (q : unitInterval×curtainFilledNeighborhood x d n) :
    capBranchedProjection x d n (curtainFilledContraction x d n hn q).val=
      (curtainBaseHomotopy x d (q.1,curtainFilledBase x d n q.2)).val :=
  terminalFilledHomotopy_projection x d n (curtainTerminalData x d n) q

def curtainFilledDeformation (hn : 0<n) :
    (ContinuousMap.id (curtainFilledNeighborhood x d n)).Homotopy
      ((curtainAxisInNeighborhood x d n hn).comp (curtainFilledRetraction x d n)) where
  toFun := curtainFilledContraction x d n hn
  continuous_toFun := (curtainFilledContraction x d n hn).continuous
  map_zero_left := curtainFilledContraction_zero x d n hn
  map_one_left := curtainFilledContraction_one x d n hn

def curtainFilledSurfaceEquiv (hn : 0<n) :
    ContinuousMap.HomotopyEquiv (curtainFilledNeighborhood x d n) (CapSurface x) where
  toFun := curtainFilledRetraction x d n
  invFun := curtainAxisInNeighborhood x d n hn
  left_inv := ⟨(curtainFilledDeformation x d n hn).symm⟩
  right_inv := by
    have h : (curtainFilledRetraction x d n).comp (curtainAxisInNeighborhood x d n hn)=
        ContinuousMap.id (CapSurface x) := by
      apply ContinuousMap.ext
      exact curtainFilledRetraction_axis x d n hn
    rw [h]

#print axioms curtainTerminalData
#print axioms curtainFilledContraction
#print axioms curtainFilledSurfaceEquiv
end KnotHolonomy.ContractRevision20261109.SourceCurtainFilledHomotopy
