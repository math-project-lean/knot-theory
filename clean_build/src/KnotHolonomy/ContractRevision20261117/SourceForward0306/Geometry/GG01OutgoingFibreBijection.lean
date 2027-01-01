import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingDeckReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceNativeDiskFibers SourceCapPositiveDeckMonodromy
private def sourceFinModGG01 (n : ℕ) (hn : 0<n) : Fin n ≃ Multiplicative (ZMod n) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact Equiv.refl _
#check @sourceFinModGG01
variable {a : axisPlane} {R : ℝ}
include hn in
theorem outgoingFibreBijection (H : C(Metric.ball a R × puncturedNativeDisk R,SourceCapComplement x d))
    (L : C(Metric.ball a R × puncturedNativeDisk R,CapCyclicComplementCover x d n))
    (proj : ∀ q, capProj x d n (L q)=H (q.1,nativeDiskCover n R q.2))
    (plus : ∀ q,L (origPositive n q)=capPositiveDeck x d n (L q))
    (b : Metric.ball a R) (v : puncturedNativeDisk R) :
    let y := nativeDiskCover n R v
    ∃ e : (nativeDiskCover n R ⁻¹' {y}) ≃ (capCyclicCoverProjection x d n ⁻¹' {H (b,y)}),
      ∀ z,(e z).val=L (b,z.val) := by
  let y := nativeDiskCover n R v
  let A := nativeDiskCover n R ⁻¹' {y}
  let B := capCyclicCoverProjection x d n ⁻¹' {H (b,y)}
  let T (z : A) : B := ⟨L (b,z.val),by
    change capProj x d n (L (b,z.val))=H (b,y)
    rw [proj]; exact congrArg (fun c=>H (b,c)) z.property⟩
  let σ (z : A) : A := ⟨nativeDiskPositiveDeck n R z.val,(nativeDiskPositiveDeck_cover n hn R z.val).trans z.property⟩
  let τ := capPositiveDeckOnFiber x d n (H (b,y))
  have comm : Semiconj T σ τ := fun z=>Subtype.ext (plus (b,z.val))
  let e := ((nativeDiskFiberEquiv n hn R y).symm.trans (sourceFinModGG01 n hn)).trans (capCyclicFiberEquiv x d n (H (b,y)))
  letI : NeZero n := ⟨hn.ne'⟩
  letI : Finite A := Finite.of_equiv (Fin n) (nativeDiskFiberEquiv n hn R y)
  have onto : Surjective T := by
    intro t
    let z : A := ⟨v,rfl⟩
    obtain ⟨k,_,hk⟩ := capSheet_orbit_positive x d n (T z) t
    exact ⟨σ^[k] z,((comm.iterate_right k) z).trans hk⟩
  have inj : Injective (e.symm ∘ T) := Finite.injective_iff_surjective.mpr (e.symm.surjective.comp onto)
  exact ⟨Equiv.ofBijective T ⟨inj.of_comp,onto⟩,fun _=>rfl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingFibreBijection
