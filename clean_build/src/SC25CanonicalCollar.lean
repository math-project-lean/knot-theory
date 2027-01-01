import SC25CanonicalGenerators

/-! Consecutive witnesses of the unchanged actual GC01 certificate.
Keeping the collar and the literal generator family together permits an
honest comparison with the separately chosen original PD11 class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def canonicalCollarRadius := Classical.choose (GC01.actualGC01Data x d n hn).certificate
def canonicalCollarRadius_spec := Classical.choose_spec (GC01.actualGC01Data x d n hn).certificate
def canonicalCollarFlow := Classical.choose (canonicalCollarRadius_spec x d n hn).2
def canonicalCollarFlow_spec := Classical.choose_spec (canonicalCollarRadius_spec x d n hn).2
def canonicalCollarHomeomorph := Classical.choose (canonicalCollarFlow_spec x d n hn)
def canonicalCollarHomeomorph_spec := Classical.choose_spec (canonicalCollarFlow_spec x d n hn)
def canonicalCollarOpen := Classical.choose (canonicalCollarHomeomorph_spec x d n hn).2.2.2
def canonicalCollarOpen_spec := Classical.choose_spec (canonicalCollarHomeomorph_spec x d n hn).2.2.2
def canonicalCollarBoundaryLaw := Classical.choose (canonicalCollarOpen_spec x d n hn)
def canonicalCollarPacket := Classical.choose_spec (canonicalCollarOpen_spec x d n hn)

def canonicalDoubleGenerators := GC01.actualDoubleGeneratorChart x d n hn
  (range (fun z : (GC01.actualBoundary x d n hn) ×ˢ
    Ico 0 (canonicalCollarRadius x d n hn) => canonicalCollarFlow x d n hn z.val)) (canonicalCollarRadius x d n hn)
  (canonicalCollarOpen x d n hn)
  (GC01.collarProductHomeomorph (GC01.actualBoundary x d n hn)
    (canonicalCollarRadius x d n hn) (canonicalCollarFlow x d n hn)
    (canonicalCollarHomeomorph x d n hn)) (canonicalCollarBoundaryLaw x d n hn)

theorem canonicalDoubleGenerators_laws :
    GC01.ProducedGeneratorOrientationLaws x d n hn (canonicalDoubleGenerators x d n hn)
      (GC01.actualGC01Data x d n hn).atlas :=
  (canonicalCollarPacket x d n hn).2.2.2.2.1

theorem canonicalDoubleGenerators_interior (side : Bool) (p : SC01.Filled x d n) :
    canonicalDoubleGenerators x d n hn (Sum.inl (side,p)) =
      GC01.actualDoubleInteriorChart x d n hn side p := rfl

def canonicalCollar_clock := (canonicalCollarPacket x d n hn).2.2.2.2.2.1
def canonicalCollar_inverse := (canonicalCollarPacket x d n hn).2.2.2.2.2.2.1
def canonicalCollar_firstCopy_positive := (canonicalCollarPacket x d n hn).2.2.2.2.2.2.2.1
def canonicalCollar_seam_cover := (canonicalCollarPacket x d n hn).2.2.2.2.2.2.2.2.1
def canonicalCollar_zero := (canonicalCollarPacket x d n hn).2.2.2.2.2.2.2.2.2.1
def canonicalCollar_local_calibration := (canonicalCollarPacket x d n hn).2.2.2.2.2.2.2.2.2.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
