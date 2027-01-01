import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20Data
import KnotHolonomy.ContractRevision20261109.SourceCapCyclicMonodromy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapCyclicCover SourceCapCyclicMonodromy SourceCoveringActualMonodromy
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open TauCeti
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Literally the pullback of the original cap cyclic projection by the
original boundary inclusion, not a replacement cover. -/
abbrev ActualBoundaryCover (n : ℕ) :=
  Function.Pullback (capCyclicCoverProjection x d n) (sourceCapBoundaryInclusion x d)

def actualBoundaryCoverCap (n : ℕ) : C(ActualBoundaryCover x d n,CapCyclicComplementCover x d n) :=
  ⟨Function.Pullback.fst,continuous_fst.comp continuous_subtype_val⟩

def actualBoundaryCoverProjection (n : ℕ) : C(ActualBoundaryCover x d n,Complement d.representative) :=
  ⟨Function.Pullback.snd,continuous_snd.comp continuous_subtype_val⟩

theorem actualBoundaryCover_readback (n : ℕ) (e : ActualBoundaryCover x d n) :
    capCyclicCoverProjection x d n (actualBoundaryCoverCap x d n e)=
      sourceCapBoundaryInclusion x d (actualBoundaryCoverProjection x d n e) := e.property

def actualBoundaryBase : Complement d.representative := capNativeMeridian x d 1 1

theorem actualBoundaryBase_inclusion :
    sourceCapBoundaryInclusion x d (actualBoundaryBase x d)=capMeridianBasepoint x d :=
  congrArg (fun f : C(Circle,SourceCapComplement x d) => f 1) (capPositiveMeridian_from_boundary x d 1)

def actualBoundaryCoverBaseFiber (n : ℕ) :
    capCyclicCoverProjection x d n ⁻¹' {sourceCapBoundaryInclusion x d (actualBoundaryBase x d)} :=
  ⟨capCyclicCoverBasepoint x d n,
    (capCyclicCoverProjection_basepoint x d n).trans (actualBoundaryBase_inclusion x d).symm⟩

def actualBoundaryCoverBasepoint (n : ℕ) : ActualBoundaryCover x d n :=
  ⟨(capCyclicCoverBasepoint x d n,actualBoundaryBase x d),(actualBoundaryCoverBaseFiber x d n).property⟩

theorem actualBoundaryCoverBasepoint_projection (n : ℕ) :
    actualBoundaryCoverProjection x d n (actualBoundaryCoverBasepoint x d n)=actualBoundaryBase x d := rfl

def projectedBoundaryLinking (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) : ℤ :=
  Multiplicative.toAdd (originalBoundaryCapInteger x d (actualBoundaryCoverProjection x d n a)
    (FundamentalGroup.fromPath ⟦gamma.map (actualBoundaryCoverProjection x d n).continuous⟧))

/-- Closing in the original cap cover forces the actual projected integer
linking to vanish modulo n. The theorem includes n=1, with no primitive or
order-two exclusion. -/
theorem projectedBoundaryLinking_mod_zero (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    (projectedBoundaryLinking x d n a gamma : ZMod n)=0 := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let g := FundamentalGroup.fromPath ⟦gamma.map (actualBoundaryCoverProjection x d n).continuous⟧
  let e : capCyclicCoverProjection x d n ⁻¹'
      {sourceCapBoundaryInclusion x d (actualBoundaryCoverProjection x d n a)} :=
    ⟨actualBoundaryCoverCap x d n a,actualBoundaryCover_readback x d n a⟩
  apply (capCyclic_anyFiber_monodromy_fixed_iff x d n e
    (FundamentalGroup.map (sourceCapBoundaryInclusion x d) _ g)).mp
  apply hp.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk (gamma.map (actualBoundaryCoverCap x d n).continuous))
  change Path.Homotopic.Quotient.mk
      ((gamma.map (actualBoundaryCoverCap x d n).continuous).map hp.continuous) =
    Path.Homotopic.Quotient.mk
      (((gamma.map (actualBoundaryCoverProjection x d n).continuous).map
        (sourceCapBoundaryInclusion x d).continuous).cast _ _)
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact actualBoundaryCover_readback x d n (gamma t)

theorem projectedBoundaryLinking_multiple (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    ∃ k : ℤ, projectedBoundaryLinking x d n a gamma=(n:ℤ)*k := by
  have h : (n:ℤ) ∣ projectedBoundaryLinking x d n a gamma :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (projectedBoundaryLinking_mod_zero x d n a gamma)
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.projectedBoundaryLinking_mod_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.projectedBoundaryLinking_multiple
