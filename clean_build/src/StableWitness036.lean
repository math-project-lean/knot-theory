import CapBalance036
import ColourData036
import ColourFrames036
import ColourCore036
import ColourSD036
import ColourJet036
import TransferColour036
import ColourIndex036
import FixedData036
import ColourWrapper036
import MinusSwitch036
import PlusSwitch036
noncomputable section
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
namespace Knot036.Recolour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open Geometry.GG26CanonicalFibre
open P037SameWitness Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open Knot036.Neck
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy (actualGeometryConditions_withWeight)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity
set_option Elab.async false
set_option autoImplicit false
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (r : ℝ)
  (ρ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ)
open P037OriginalFlat P037ActualNative
open P037BandFields


private theorem balance {P Q R U : Prop} {a b c d : ℤ} (h : P → Q → a+b = -4)
    (f : R → P ∧ a = c) (g : U → Q ∧ b = d) : R → U → c+d = -4 :=
  fun hr hu => (congrArg₂ (fun x y : ℤ => x+y) (f hr).2.symm (g hu).2.symm).trans
    (h (f hr).1 (g hu).1)

theorem stable_witness :
    ∃ w : Paired x d n S hn anchor,
      ∀ (δ : Bool → ℝ) (ψ : ASDGeometry.Complement S.completion → ℝ),
      ∃ w' : Paired x d n (withWeight S δ ψ) hn anchor,
        fixedTest x d n S hS hAb pos anchor hn w δ →
          cap_balance x d n (withWeight S δ ψ) (actualGeometryConditions_withWeight S hS δ ψ)
            hAb pos anchor hn w' := by
  refine Exists.elim (common_seed x d n S hS pos anchor hn) fun w hw => ?_
  refine ⟨w,?_⟩
  intro δ ψ
  refine Exists.elim (hw δ ψ) fun v hv => ?_
  refine ⟨v,?_⟩
  intro h
  let W := withWeight S δ ψ
  let G := actualGeometryConditions_withWeight S hS δ ψ
  have p := minus_switch x d n S hS hAb pos anchor hn (δ false) δ ψ w.B v.B hv
  have q := plus_switch x d n S hS hAb pos anchor hn (δ true) δ ψ w.B v.B hv
  have z := balance h p q
  k036_bind (Iff.mpr (same_rates x d n W G hAb pos anchor hn v)) from_slots [z]

#print axioms stable_witness
end Knot036.Recolour
end
