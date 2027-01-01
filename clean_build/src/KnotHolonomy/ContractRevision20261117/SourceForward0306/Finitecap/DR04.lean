import P029DR04Compatibility
import P029OrdinaryInverse
import P029InverseClasses

universe uRaw36

/-!
# P029 / DR04 — exact original global de Rham comparison

This is the canonical original DR04 output, specialized throughout to the
unchanged Raw, Filled, boundary pair, finite selected cover, SC01 trace kernel,
SC22 integral, AD05 augmentation and AD06 contravariant cochain comparison.
The finite Čech comparison and all inverse witnesses are proved upstream in
this bounded implementation. No desired comparison theorem is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC01 DR01 SC20Actual P022Homological P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- The small generic outer record prevents generation of recursors that
unfold the large original geometric carriers. The named specialization below
fixes every map and every proposition to the original P029 obligation. -/
structure DR04DataCore (A R C : Type)
    (PA : A → Prop) (PR : R → Prop)
    (PTA PTR PIA PIR : Prop)
    (PF : A → R → Prop) (PB : A → Prop)
    (PC : R → C → Prop) (PE : C → Prop)
    (PDA : A → Prop) (PDR : R → Prop) where
  DR_abs : A
  DR_rel : R
  connecting : C
  DR_abs_toLinearMap : PA DR_abs
  DR_rel_toLinearMap : PR DR_rel
  absoluteFiniteCech : PTA
  relativeFiniteCech : PTR
  absoluteInverseRepresentatives : PIA
  relativeInverseRepresentatives : PIR
  forget : PF DR_abs DR_rel
  boundary : PB DR_abs
  connecting_square : PC DR_rel connecting
  connecting_extension : PE connecting
  absolute_deck : PDA DR_abs
  relative_deck : PDR DR_rel

section OriginalSpecialization
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (OmegaB x d n hn q) := boundaryGroups x d n hn
local instance : ∀q,Module ℂ (OmegaB x d n hn q) := boundaryMods x d n hn
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance
local instance : ∀q,AddCommGroup (P029Absolute.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q,Module ℂ (P029Absolute.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q,AddCommGroup (P029RelativeCoordinates.Total x d n hn raw q) := fun _ => inferInstance
local instance : ∀q,Module ℂ (P029RelativeCoordinates.Total x d n hn raw q) := fun _ => inferInstance

/-- Exact named original DR04 contract: actual finite Čech comparisons,
ordinary absolute and relative isomorphisms, original forget/boundary/
connecting, inverse representatives with corrections and primitives, and
positive geometric deck equivariance. -/
abbrev DR04Data := DR04DataCore
  (∀ q, HF x d n hn q ≃ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q)
  (∀ q, HRel x d n hn q ≃ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q)
  (∀ q, HB x d n hn q →ₗ[ℂ] HRel x d n hn (q+1))
  (fun A => ∀q,(A q).toLinearMap=P029Ordinary.absoluteH x d n hn raw q)
  (fun R => ∀q,(R q).toLinearMap=P029Ordinary.relativeH x d n hn raw q)
  (ComparisonWitness
    (fun q => P029Absolute.Total x d n hn raw q)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029Absolute.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.absoluteIntegral x d n hn raw q).toAddMonoidHom))
  (ComparisonWitness
    (fun q => P029RelativeCoordinates.Total x d n hn raw q)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029RelativeCoordinates.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.relativeIntegral x d n hn raw q).toAddMonoidHom))
  (ComparisonWitness
    (fun q => OmegaF x d n hn q)
    (fun q => (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dFilled x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (P029Ordinary.absoluteRepresentativeLinear x d n hn raw q).toAddMonoidHom))
  (ComparisonWitness
    (fun q => Erel x d n hn q)
    (fun q => (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (dRel x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (P029Ordinary.relativeRepresentativeLinear x d n hn raw q).toAddMonoidHom))
  (fun A R => ∀q a,A q (SC01.forgetRelative x d n hn q a)=
    P029Ordinary.ordinaryForgetH x d n hn q (R q a))
  (fun A => ∀q a,P029Boundary.ordinaryH x d n hn raw q (traceCohomology x d n hn q a)=
    P029Boundary.ordinaryRestrictionH x d n hn q (A q a))
  (fun R C => ∀q b,R (q+1) (C q b)=
    P029Boundary.ordinaryConnecting x d n hn q (P029Boundary.ordinaryH x d n hn raw q b))
  (fun C => ∀q (b : Cycles (dBoundary x d n hn) q)
      (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val),
    C q ((Boundaries (dBoundary x d n hn) (dBoundary_sq x d n hn) q).mkQ b)=
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) (q+1)).mkQ
        (P029Boundary.extensionDerivative x d n hn q b a ha)))
  (fun A => ∀q a,A q (P029Compatibility.absolutePositiveFormH x d n hn q a)=
    P029Ordinary.absoluteOrdinaryPositiveH x d n hn q (A q a))
  (fun R => ∀q a,R q (P029Compatibility.relativePositiveFormH x d n hn q a)=
    P029SC28.ordinaryPositiveCohomology x d n hn q (R q a))

/-- Bounded material constructor of every original DR04 field, using only
its original geometric inputs and the verified original upstream outputs. -/
def actualDR04Data : DR04Data x d n hn raw where
  DR_abs := P029DeRham.absolute x d n hn raw
  DR_rel := P029DeRham.relative x d n hn raw
  connecting := P029DeRham.connecting x d n hn raw
  DR_abs_toLinearMap := P029DeRham.absolute_toLinearMap x d n hn raw
  DR_rel_toLinearMap := P029DeRham.relative_toLinearMap x d n hn raw
  absoluteFiniteCech := P029FiniteCech.absolute_native_comparison x d n hn raw
  relativeFiniteCech := P029FiniteCech.relative_native_comparison x d n hn raw
  absoluteInverseRepresentatives := P029Ordinary.absolute_comparison x d n hn raw
  relativeInverseRepresentatives := P029Ordinary.relative_comparison x d n hn raw
  forget := P029DeRham.forget x d n hn raw
  boundary := P029DeRham.boundary x d n hn raw
  connecting_square := P029DeRham.connecting_square x d n hn raw
  connecting_extension := P029DeRham.connecting_extension x d n hn raw
  absolute_deck := P029DeRham.absolute_deck x d n hn raw
  relative_deck := P029DeRham.relative_deck x d n hn raw

/-- The actual data's named maps have the identical actual forward integral. -/
@[simp] theorem actualDR04Data_absolute (q : ℕ) (a : HF x d n hn q) :
    (actualDR04Data x d n hn raw).DR_abs q a = P029Ordinary.absoluteH x d n hn raw q a := rfl

@[simp] theorem actualDR04Data_relative (q : ℕ) (a : HRel x d n hn q) :
    (actualDR04Data x d n hn raw).DR_rel q a = P029Ordinary.relativeH x d n hn raw q a := rfl

end OriginalSpecialization
end KnotHolonomy.ContractRevision20261117.SourceForward0306
