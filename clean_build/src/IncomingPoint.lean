import K036ExplicitApplication
import K036TargetAllOrders
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import IncomingPosting
import PhysicalControls
import IncomingSlots
import IncomingZone
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationNativeCoordinates NativeFiniteJets
open Knot036.Atlas

section PointAssembly
open NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport Knot036.Cutoff
universe u₁ v₁ w₁ s₁
variable (D : OriginalNativeAnalyticChannel.{u₁,v₁})
    (S : OriginalNativeAnalyticChannel.{w₁,s₁})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "SA" => S.atlas
local notation "pD" => (DA).projection i
local notation "pS" => (SA).projection j

private theorem incomingSymbolOfLocalSlots
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (φ : (DA).Model → (SA).Model)
    (hx : x ∈ (DA).domain i) (hy : (φ x) ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hg : ∀ v w, S.metric.tensor j (φ x) (L v) (L w) = D.metric.tensor i x v w)
    (hstar : StarCopy D.hodge i x S.hodge j (φ x) L J)
    (f : D.Base → ℝ) (hf : ∀ p, 0 ≤ f p)
    (s : S.SourceCore) (r : D.SourceCore) (t : D.TargetCore)
    (hφ : ContDiffAt ℝ ∞ φ x)
    (hk : DifferentiableAt ℝ (fun z => f (pD z)) x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hcol : ∀ v u, D.connection.coefficient i x v u = 0)
    (hcol' : ∀ v u, S.connection.coefficient j (φ x) v u = 0)
    (hmet : ∀ v u, L (D.connection.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j (φ x) (L v) (L u))
    (U W : Set (DA).Model)
    (hu : U ∈ 𝓝 x) (hw : W ∈ 𝓝 x)
    (weight : ∀ z ∈ W, f (pD z) ≠ 0 → D.weight.val (pD z) = S.weight.val (pS (φ z)))
    (slots : ∀ z ∈ U, z ∈ W →
      (∀ v, r.val i z ![v] = f (pD z) • J (s.val j (φ z) ![fderiv ℝ φ z v])) ∧
      t.1.val i z Fin.elim0 = f (pD z) • J ((nativeCore S CL s).1.val j (φ z) Fin.elim0) ∧
      ∀ v : Fin 2 → (DA).Model, t.2.val.val i z v =
        f (pD z) • J ((nativeCore S CL s).2.val.val j (φ z) (fun a => fderiv ℝ φ z (v a))))
    (p : D.Base) (q : S.Base) (hp : pD x = p) (hq : pS (φ x) = q) :
    SymbolAt D (nativeCore D BL r - t) f p (sourceEnergy S 0 s q) := by
  have hU : ∀ᶠ z in 𝓝 x, z ∈ U := hu
  have hW : ∀ᶠ z in 𝓝 x, z ∈ W := hw
  have sourceSlot : ∀ᶠ z in 𝓝 x, ∀ v, r.val i z ![v] =
      f (pD z) • J (s.val j (φ z) ![fderiv ℝ φ z v]) :=
    (hU.and hW).mono fun z hz => (slots z hz.1 hz.2).1
  have low := slots x hU.self_of_nhds hW.self_of_nhds
  have high := (congrArg (fun P : (DA).Model →L[ℝ] (SA).Model =>
    ∀ v : Fin 2 → (DA).Model, t.2.val.val i x v =
      f (pD x) • J ((nativeCore S CL s).2.val.val j (φ x) (fun a => P (v a)))) hL).mp low.2.2
  have h := flat_symbol D S i x j (φ x) L J BL CL hx hy e hg hstar φ f hf s r t
    rfl hφ hk hL hcol hcol' hmet (hW.mono weight) sourceSlot
    low.2.1 high
  exact (congrArg₂ (fun a b => SymbolAt D (nativeCore D BL r - t) f a
    (sourceEnergy S 0 s b)) hp hq).mp h

private theorem incomingSymbolOfZones {Space I : Type*}
    (cS : (SA).Chart) (full : (SA).domain cS = Set.univ)
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (s : S.SourceCore) (r : D.SourceCore) (t : D.TargetCore)
    (f : D.Base → ℝ) (hf : ∀ p, 0 ≤ f p)
    (domain : Set Space) (back : (DA).Chart → (DA).Model → Space)
    (π : Space → D.Base) (ρ : Space → S.Base)
    (W : I → (DA).Chart → Set (DA).Model)
    (ψ : I → (DA).Chart → (DA).Model → (SA).Model)
    (positive : ((DA).Model ≃L[ℝ] (SA).Model) → Prop)
    (copy : ∀ (_ : I) j, S.colour cS ≃ₗᵢ[ℝ] D.colour j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hopen : ∀ i j, IsOpen (W i j))
    (hsmooth : ∀ i j, ∀ z ∈ W i j, ContDiffAt ℝ ∞ (ψ i j) z)
    (hback : ∀ j z, (DA).projection j z = π (back j z))
    (hproj : ∀ i j z, z ∈ W i j → (SA).projection cS (ψ i j z) = ρ (back j z))
    (hcol : ∀ j z v u, D.connection.coefficient j z v u = 0)
    (hcol' : ∀ z v u, S.connection.coefficient cS z v u = 0)
    (hk : ∀ j z, z ∈ (DA).domain j → DifferentiableAt ℝ (fun y => f ((DA).projection j y)) z)
    (weight : ∀ i j z, z ∈ W i j → f ((DA).projection j z) ≠ 0 →
      D.weight.val ((DA).projection j z) = S.weight.val ((SA).projection cS (ψ i j z)))
    (slots : ∀ i j z, z ∈ (DA).domain j → z ∈ W i j →
      (∀ v, r.val j z ![v] = f ((DA).projection j z) • copy i j
        (s.val cS (ψ i j z) ![fderiv ℝ (ψ i j) z v])) ∧
      t.1.val j z Fin.elim0 = f ((DA).projection j z) • copy i j
        ((nativeCore S CL s).1.val cS (ψ i j z) Fin.elim0) ∧
      ∀ v : Fin 2 → (DA).Model, t.2.val.val j z v =
        f ((DA).projection j z) • copy i j ((nativeCore S CL s).2.val.val cS (ψ i j z)
          (fun a => fderiv ℝ (ψ i j) z (v a))))
    (geometry : ∀ i j z (T : (DA).Model ≃L[ℝ] (SA).Model),
      ContDiffAt ℝ ∞ (ψ i j) z → fderiv ℝ (ψ i j) z = T.toContinuousLinearMap →
      SmoothMetric (D.metric.tensor j) z → SmoothMetric (S.metric.tensor cS) (ψ i j z) →
      positive T →
      (∀ᶠ y in 𝓝 z, ∀ v w, S.metric.tensor cS (ψ i j y)
        (fderiv ℝ (ψ i j) y v) (fderiv ℝ (ψ i j) y w) = D.metric.tensor j y v w) →
      (∀ v w, S.metric.tensor cS (ψ i j z) (T v) (T w) = D.metric.tensor j z v w) ∧
      StarCopy D.hodge j z S.hodge cS (ψ i j z) T (copy i j) ∧
      ∀ v w, T (D.connection.christoffel j z v w) =
        fderiv ℝ (fderiv ℝ (ψ i j)) z v w + S.connection.christoffel cS (ψ i j z) (T v) (T w))
    (zones : ∀ p ∈ domain, ∃ (i : I) (j : (DA).Chart) (z : (DA).Model) (T : (DA).Model ≃L[ℝ] (SA).Model),
      back j z = p ∧ z ∈ (DA).domain j ∧ z ∈ W i j ∧
      positive T ∧ fderiv ℝ (ψ i j) z = T.toContinuousLinearMap ∧
      ∀ᶠ y in 𝓝 z, ∀ v w, S.metric.tensor cS (ψ i j y)
        (fderiv ℝ (ψ i j) y v) (fderiv ℝ (ψ i j) y w) = D.metric.tensor j y v w) :
    ∀ p ∈ domain, SymbolAt D (nativeCore D BL r - t) f (π p) (sourceEnergy S 0 s (ρ p)) := by
  intro p hp
  obtain ⟨a,b,z,T,he,hz,hw,ht,hT,hg⟩ := zones p hp
  have hW := (hopen a b).mem_nhds hw
  have hψ := hsmooth a b z hw
  have hi : ψ a b z ∈ (SA).domain cS :=
    (congrArg (fun U : Set (SA).Model => ψ a b z ∈ U) full).mpr (Set.mem_univ _)
  have H := geometry a b z T hψ hT (smooth_metric D b z hz)
    (smooth_metric S cS (ψ a b z) hi) ht hg
  exact incomingSymbolOfLocalSlots D S b z cS T (copy a b) BL CL (ψ a b) hz hi e H.1 H.2.1
    f hf s r t hψ (hk b z hz) hT (hcol b z) (hcol' (ψ a b z)) H.2.2
    ((DA).domain b) (W a b) (((DA).domain_open b).mem_nhds hz) hW
    (weight a b) (slots a b) (π p) (ρ p)
    ((hback b z).trans (congrArg π he)) ((hproj a b z hw).trans (congrArg ρ he))

end PointAssembly

section PointGeometry
open NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Knot036.Cutoff P043EuclideanMetricPullback
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private theorem incomingPointGeometry {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : X ≃ₗᵢ[ℝ] X) (a b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (z : E4) (φ : E4 → E4) (L : E4 ≃L[ℝ] E4)
    (hφ : ContDiffAt ℝ ∞ φ z) (hL : fderiv ℝ φ z = L.toContinuousLinearMap)
    (ha : SmoothMetric a z) (hb : SmoothMetric b (φ z))
    (ht : 0 < L.toLinearMap.det)
    (hg : ∀ᶠ q in 𝓝 z, ∀ v w, b (φ q) (fderiv ℝ φ q v) (fderiv ℝ φ q w) = a q v w) :
    (∀ v w, b (φ z) (L v) (L w) = a z v w) ∧
    (∀ t : NativeAlternating 4 2 X,
      P039CalibratedHodge.starOperator (std) X (a z)
        (P030GG42Retained.alternatingPullbackEquiv 2 L c t) =
      P030GG42Retained.alternatingPullbackEquiv 2 L c
        (P039CalibratedHodge.starOperator (std) X (b (φ z)) t)) ∧
    ∀ v w, L (coefficient a z v w) =
      fderiv ℝ (fderiv ℝ φ) z v w + coefficient b (φ z) (L v) (L w) := by
  have hm := (congrArg (fun P : E4 →L[ℝ] E4 => ∀ v w,
    b (φ z) (P v) (P w) = a z v w) hL).mp hg.self_of_nhds
  exact ⟨hm,flat_star (a z) (b (φ z)) L c ht hm,flat_lc a b z φ L hφ hL ha hb hg⟩

end PointGeometry



universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037IncomingShort.chartedSpace x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) SphereTimeModel C D F i j


local notation "Ix" => (P037IncomingOriented.nativeAtlas x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le).Chart
local notation "Jx" => P043IncomingCylinderAtlas.ChartIndex
local notation "Y" => IncomingCylinder
local notation "ZChart" => P043IncomingCylinderAtlas.charts n
local notation "ng" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "zg" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "τ[" i "," j "]" => cylinderToCap[i,j.1]
local notation "φ[" i "," j "]" => (fun z : E4 => localToGlobal (𝓡 4) C L i (cylinderToCap[i,j.1] z))
local notation "πZ" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "πN" => physicalProjection x d n

local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) false
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ωZ" => (ZU).weight
local notation "ωN" => (NU).weight
local notation "PZ" => (ZU).atlas.projection
local notation "PN" => (NU).atlas.projection
local notation "K₁" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "fc" => fCylinder x d n S hn anchor B false
local notation "idF" => LinearIsometryEquiv.refl ℝ (Col)


include hphi in
theorem incoming_posting_symbol
    (BL : NativeAdjointLaws (ZU).atlas (ZU).atlasLaws (ZU).colour (ZU).adjoint)
    (CL : NativeAdjointLaws (NU).atlas (NU).atlasLaws (NU).colour (NU).adjoint)
    (s : (NU).SourceCore) :
    letI := CS; ∀ p ∈ (F).source,
    SymbolAt ZU (nativeCore ZU BL (runLinear K₁ s) - runLinear K₀ (nativeCore NU CL s)) fc
      (πZ p) (sourceEnergy NU 0 s (πN (F p))) := by
  letI := CS
  have hsmooth : ∀ (i : Ix) (j : Jx) (z : E4), z ∈ (τ[i,j]).source →
      ContDiffAt ℝ ∞ (φ[i,j]) z := by
    intro i j z hφ
    have hq : (τ[i,j]) z ∈ (C i).target := (C i).map_source hφ.2.2
    let Λ := localToGlobal (𝓡 4) C L i
    have hΛ : (τ[i,j]) z ∈ Λ.source :=
      (congrArg (fun U : Set E4 => (τ[i,j]) z ∈ U) (localToGlobal_source (𝓡 4) C L i)).mpr hq
    exact
      (Λ.contMDiffOn_toFun.contDiffOn.contDiffAt (Λ.open_source.mem_nhds hΛ)).comp z
        ((τ[i,j]).contMDiffOn_toFun.contDiffOn.contDiffAt ((τ[i,j]).open_source.mem_nhds hφ))
  let r := k036_call (runLinear K₁) [s]
  let u := nativeCore NU CL s
  let t := k036_call (runLinear K₀) [u]
  have hf : ∀ q, 0 ≤ (fc) q := fun q =>
    (cylinder_quadrant x d n S anchor hn w false q).1.1
  p053_kernel_application (incomingSymbolOfZones ZU NU (Space := Y) (I := Ix))
    [(),P043IncomingPhysicalAtlas.full_domain x d n,BL,CL,s,r,t,fc,hf,(F).source,
     (fun (j : Jx) (z : E4) => (D j.1).symm z),πZ,(fun p : Y => πN (F p)),
     (fun (i : Ix) (j : Jx) => (τ[i,j]).source),
     (fun (i : Ix) (j : Jx) => φ[i,j]),
     (fun T : E4 ≃L[ℝ] E4 => 0 < T.toLinearMap.det),
     (fun (_ : Ix) (_ : Jx) => idF), Equiv.refl (Fin 4),
     (fun (i : Ix) (j : Jx) => (τ[i,j]).open_source),
     hsmooth,
     (fun (j : Jx) (z : E4) => Eq.refl (πZ ((D j.1).symm z))),
     incoming_point_proj x d n hn S hS hAb anchor w D26,
     (fun (_ : Jx) (_ : E4) (_ : E4) (_ : Col) => Eq.refl (0 : Col)),
     (fun (_ : E4) (_ : E4) (_ : Col) => Eq.refl (0 : Col)),
     incoming_point_smooth x d n hn S hS hAb anchor w D26,
     incoming_point_weight x d n hn S hS hAb anchor w D26 hphi,
     k036_call (incoming_posting_slots x d n hn S hS hAb anchor w D26) [s,u],
     (fun (i : Ix) (j : Jx) (z : E4) (T : E4 ≃L[ℝ] E4) =>
       incomingPointGeometry (idF) ((zg).tensor j) ((ng).tensor ()) z φ[i,j] T),
     incoming_zone x d n hn S hS anchor w]

#print axioms incoming_posting_symbol
end Knot036.Back.Incoming
end
