import P053E29PhysicalNormSpec

/- Original module P053E29RootCap: namespace/API preserved; outer scope closed as at EOF. -/
/-! C09 receives compact-band Rellich on its proper original root sector.
The full signed cap/cylinder core, all exterior degrees, actual quotient
measure and original positive weight remain those of P053E29CapReceivers.
Only the original root I12/I13 localization/reconstruction outputs are received;
the compact operator and target convergence are constructed below. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open NativePositiveWeights
open P038.LocalizedCompletion P053.RellichNativeFinite

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original P037OriginalFlat P037ActualNative P046RD02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open scoped P053E29Cap
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "colour" => P046RD02.originalColour x d S hS hAb anchor

/- Exact original Cartan-zero root condition in every actual tensor
slot. The real and imaginary LOWER components remain unrestricted. -/

def originalRootCore (q : ℕ) : Submodule ℝ (Core x d S hS hAb anchor D26 hn G part q) where
  carrier a := ∀ i z, z ∈ (A).domain i → ∀ v : Fin q → (A).Model,
    colour (a.val.val i z v) 0 = 0
  zero_mem' := by
    intro i z hz v
    change colour 0 0 = 0
    rw [map_zero]
    rfl
  add_mem' := by
    intro a b ha hb i z hz v
    change colour (a.val.val i z v + b.val.val i z v) 0 = 0
    rw [map_add,PiLp.add_apply,ha i z hz v,hb i z hz v,add_zero]
  smul_mem' := by
    intro r a ha i z hz v
    change colour (r • a.val.val i z v) 0 = 0
    rw [map_smul,PiLp.smul_apply,ha i z hz v,smul_zero]

local instance rootCoreAdd (q : ℕ) : AddCommGroup
    (originalRootCore x d S hS hAb anchor D26 hn G part q) := Submodule.addCommGroup _
local instance rootCoreModule (q : ℕ) : Module ℝ
    (originalRootCore x d S hS hAb anchor D26 hn G part q) := inferInstance

variable {q : ℕ} (N : PhysicalNorm x d S hS hAb anchor D26 hn G part q)

def originalRootForm (m : ℕ) : PreInnerProductSpace.Core ℝ
    (originalRootCore x d S hS hAb anchor D26 hn G part q) :=
  pullbackPreInner (N.form m) (originalRootCore x d S hS hAb anchor D26 hn G part q).subtype

theorem originalRootForm_inner (m : ℕ)
    (a b : originalRootCore x d S hS hAb anchor D26 hn G part q) :
    (originalRootForm x d S hS hAb anchor D26 hn G part N m).inner a b =
      (N.form m).inner a.val b.val := rfl


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
