import KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2SeedBundle
import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalEndReferenceBundle
import KnotHolonomy.ContractRevision20261027.NativeActualFixedEndGeometryBundle

/-!
Exact original bodies for one actual same-object native supplier.
The same original A0 and full Ambient-index partition/weights/finsupport, literal full ambient unitary charts, and original native End/Adjoint D0 on the same fixed H/J; every original globally smooth T,s and point/tangent.

The original non-import bodies, options, complete public types, all quantifiers,
norms, topologies and signs are preserved byte-for-byte in isolated sections.
The already constructed fixed-geometry and preceding native suppliers remain
external owners. Old fragment owners are not imported alongside those owners.

UNEXECUTED new assembly. Historical comments inside exact bodies retain their
creation state; original actual SOURCE receipts govern each input's status.
Actual preceding owner SOURCE and strict gates are required before the matching
new whole SOURCE/qualification steps. A failed strict98 is never an authority.
No native gate or the original 120-second/6000MB/500000-heartbeat ceiling changes.
Full cover, joint Raw GeometryConditions, weighted analytic transport, Thom--Euler,
full03.06 and 6--10 completion remain separate.
-/


section SeedNativeExactBody01

/-!
The actual qualified ambient seed partition, restricted to the original
complement with EVERY original ambient index. No new partition is selected.
The values and the finite active index set are literally those of the same
ambient partition at the same physical point. In particular, centers lying
outside the complement are retained whenever their weights are nonzero.

This is input data for the actual induced End/adjoint derivative. It is not
the native induced derivative, a regularity hypothesis, or a Raw output.
UNEXECUTED candidate; no SOURCE, strict, external or adoption credit.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261027


namespace KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedPartition

universe u

section ActualOpenRestriction

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (U : TopologicalSpace.Opens M)

private def restrictedSeedDomain (a : M) : TopologicalSpace.Opens U :=
  ⟨Subtype.val ⁻¹' (NativeActualAmbientUnitaryCover.domain B a : Set M),
    (NativeActualAmbientUnitaryCover.domain B a).isOpen.preimage continuous_subtype_val⟩

/-- Pull back the actual functions; retain the entire original index type M. -/
private def restrictedSeedPartition : SmoothPartitionOfUnity M (𝓡 4) U where
  toFun a :=
    ⟨fun q => (NativeActualAmbientUnitaryCover.partitionData B).val a q.val,
      ((NativeActualAmbientUnitaryCover.partitionData B).val a).contMDiff.comp
        (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞))⟩
  locallyFinite' := by
    change LocallyFinite (fun a => Subtype.val ⁻¹'
      Function.support ((NativeActualAmbientUnitaryCover.partitionData B).val a))
    exact (NativeActualAmbientUnitaryCover.partitionData B).val.locallyFinite.preimage_continuous
      continuous_subtype_val
  nonneg' a q := (NativeActualAmbientUnitaryCover.partitionData B).val.nonneg a q.val
  sum_eq_one' q _ :=
    (NativeActualAmbientUnitaryCover.partitionData B).val.sum_eq_one (Set.mem_univ q.val)
  sum_le_one' q := (NativeActualAmbientUnitaryCover.partitionData B).val.sum_le_one q.val

private theorem restrictedSeedPartition_subordinate :
    (restrictedSeedPartition B U).IsSubordinate
      (fun a => (restrictedSeedDomain B U a : Set U)) := by
  intro a q hq
  have hclosure :
      tsupport (fun x : U => (NativeActualAmbientUnitaryCover.partitionData B).val a x.val) ⊆
        Subtype.val ⁻¹' tsupport ((NativeActualAmbientUnitaryCover.partitionData B).val a) := by
    change closure (Subtype.val ⁻¹'
      Function.support ((NativeActualAmbientUnitaryCover.partitionData B).val a)) ⊆
        Subtype.val ⁻¹' closure
          (Function.support ((NativeActualAmbientUnitaryCover.partitionData B).val a))
    exact continuous_subtype_val.closure_preimage_subset _
  exact (NativeActualAmbientUnitaryCover.partitionData B).property a (hclosure hq)

private theorem restrictedSeedPartition_finsupport (q : U) :
    (restrictedSeedPartition B U).finsupport q =
      (NativeActualAmbientUnitaryCover.partitionData B).val.finsupport q.val := by
  apply Finset.ext
  intro a
  simp only [SmoothPartitionOfUnity.mem_finsupport]
  rfl

end ActualOpenRestriction

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The original ambient seed chart domain restricted to the full complement. -/
def actualSeedDomain (a : Ambient d) : TopologicalSpace.Opens (Complement G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact restrictedSeedDomain E.bundle G.complementOpen a

/-- The SAME seed weights, with all original ambient centers retained. -/
def actualSeedPartition : SmoothPartitionOfUnity (Ambient d) (𝓡 4) (Complement G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact restrictedSeedPartition E.bundle G.complementOpen

/-- Pointwise equality to the exact already chosen ambient seed partition. -/
theorem actualSeedPartition_apply (a : Ambient d) (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    actualSeedPartition G E a q =
      (NativeActualAmbientUnitaryCover.partitionData E.bundle).val a q.val := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  rfl

theorem actualSeedPartition_subordinate :
    (actualSeedPartition G E).IsSubordinate
      (fun a => (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact restrictedSeedPartition_subordinate E.bundle G.complementOpen

/-- No discarded centers and no new active indices at any original point. -/
theorem actualSeedPartition_finsupport (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    (actualSeedPartition G E).finsupport q =
      (NativeActualAmbientUnitaryCover.partitionData E.bundle).val.finsupport q.val := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact restrictedSeedPartition_finsupport E.bundle G.complementOpen q

end KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedPartition
end
end SeedNativeExactBody01

section SeedNativeExactBody02

/-!
The SAME qualified ambient seed connection, restricted by the already proved
original open-connection restriction. For every original ambient center its
flat local derivative is calculated in the exact original unitary coordinates.
The resulting pointwise weighted sum uses the original seed partition and its
complete original finite active index set, including centers outside the
complement. No replacement seed connection or partition is chosen.

The weighted formula is proved for every section differentiable at the point,
not merely a previously extendible or globally smooth subclass. The literal
zero extension is differentiated only at the interior point, through the same
original inclusion tangent. This supplies the concrete seed connection for
the subsequent native End/adjoint commutator construction; it is not that
construction itself. UNEXECUTED; no SOURCE or later verification credit.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementSeedPartition


namespace KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedDerivative

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section ActualOpenRestriction

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (U : TopologicalSpace.Opens M)
local notation "V" => ((Subtype.val : U → M) *ᵖ B.Fiber)

local instance : FiberBundle SU2Model V := NativeOpenSectionExtension.openFiberBundle B U
local instance : VectorBundle ℝ SU2Model V := NativeOpenSectionExtension.openRealVectorBundle B U
local instance : ContMDiffVectorBundle ∞ SU2Model V (𝓡 4) :=
  NativeOpenSectionExtension.openSmoothVectorBundle B U

private def restrictedSeedCoefficients (a : M) (s : (q : U) → B.Fiber q.val) (q : U) :
    SU2Model := NativeActualUnitaryLocalConnection.coordinateMap B a q.val (s q)

private def restrictedSeedLocalDerivative (a : M) (s : (q : U) → B.Fiber q.val) (q : U) :
    TangentSpace (𝓡 4) q →L[ℝ] B.Fiber q.val :=
  ((NativeActualUnitaryLocalConnection.frameMap B a q.val).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (restrictedSeedCoefficients B U a s) q)

private theorem restrictedSeedLocalDerivative_eqAmbient
    (a : M) (s : (q : U) → B.Fiber q.val) (q : U)
    (hq : q.val ∈ NativeActualAmbientUnitaryCover.domain B a)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun x : U => (⟨x, s x⟩ : TotalSpace SU2Model V)) q)
    (v : TangentSpace (𝓡 4) q) :
    restrictedSeedLocalDerivative B U a s q v =
      NativeActualUnitaryLocalConnection.localConnection B a
        (NativeOpenSectionExtension.zeroExtension B U s) q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q v) := by
  have he : NativeActualUnitaryLocalConnection.coefficientSection B a
      (NativeOpenSectionExtension.zeroExtension B U s) ∘ (Subtype.val : U → M) =
        restrictedSeedCoefficients B U a s := by
    funext x
    dsimp only [Function.comp_def, NativeActualUnitaryLocalConnection.coefficientSection,
      restrictedSeedCoefficients]
    rw [NativeOpenSectionExtension.zeroExtension_apply]
  have hc := NativeActualUnitaryLocalConnection.coefficientSection_mdifferentiableAt B a
    (NativeOpenSectionExtension.zeroExtension B U s) hq
    (NativeOpenSectionExtension.zeroExtension_mdifferentiableAt B U s q hs)
  have hi := (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).mdifferentiable (by simp)
  have hd := congrArg (fun f : U → SU2Model => mvfderiv (𝓡 4) f q v) he
  rw [mvfderiv_comp q hc (hi q)] at hd
  change NativeActualUnitaryLocalConnection.frameMap B a q.val
      (mvfderiv (𝓡 4) (restrictedSeedCoefficients B U a s) q v) =
    NativeActualUnitaryLocalConnection.frameMap B a q.val
      (mvfderiv (𝓡 4) (NativeActualUnitaryLocalConnection.coefficientSection B a
        (NativeOpenSectionExtension.zeroExtension B U s)) q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q v))
  exact congrArg (NativeActualUnitaryLocalConnection.frameMap B a q.val) hd.symm

private theorem restrictedSeedConnection_apply_sum
    (s : (q : U) → B.Fiber q.val) (q : U)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun x : U => (⟨x, s x⟩ : TotalSpace SU2Model V)) q)
    (v : TangentSpace (𝓡 4) q) :
    NativeOpenConnectionRestriction.connection B U
        (NativeActualUnitaryLocalConnection.globalConnection B) s q v =
      ∑ a ∈ (NativeActualAmbientUnitaryCover.partitionData B).val.finsupport q.val,
        (NativeActualAmbientUnitaryCover.partitionData B).val a q.val •
          restrictedSeedLocalDerivative B U a s q v := by
  rw [NativeOpenConnectionRestriction.connection_apply,
    NativeActualAmbientSU2Connection.globalConnection_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [restrictedSeedLocalDerivative_eqAmbient B U a s q
    (NativeActualAmbientSU2Connection.mem_domain_of_partition_support B ha) hs v]

end ActualOpenRestriction

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualSeedCoordinateMap (a : Ambient d) (q : Complement G) :
    E.Fiber q →L[ℂ] SU2Model := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeActualUnitaryLocalConnection.coordinateMap E.bundle a q.val

def actualSeedFrameMap (a : Ambient d) (q : Complement G) :
    SU2Model →L[ℂ] E.Fiber q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeActualUnitaryLocalConnection.frameMap E.bundle a q.val

def actualSeedCoefficients (a : Ambient d) (s : ASDConfiguration.Section E)
    (q : Complement G) : SU2Model := actualSeedCoordinateMap G E a q (s q)

def actualSeedLocalDerivative (a : Ambient d) (s : ASDConfiguration.Section E)
    (q : Complement G) : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q :=
  ((actualSeedFrameMap G E a q).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (actualSeedCoefficients G E a s) q)

/-- Exact derivative through the original inclusion, for every ambient index. -/
theorem actualSeedLocalDerivative_eqAmbient
    (a : Ambient d) (s : ASDConfiguration.Section E) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    ∀ v : TangentSpace (𝓡 4) q,
      actualSeedLocalDerivative G E a s q v =
        NativeActualUnitaryLocalConnection.localConnection E.bundle a
          (NativeActualComplementSectionExtension.actualComplementZeroExtension G E s) q.val
          (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  intro v
  exact restrictedSeedLocalDerivative_eqAmbient E.bundle G.complementOpen a s q hq hs v

/-- Literal restriction of the existing ambient seed; no new connection choice. -/
def actualSeedConnection : E.NativeConnection := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeActualComplementConnectionRestriction.actualComplementConnection G E
    (NativeActualUnitaryLocalConnection.globalConnection E.bundle)

theorem actualSeedConnection_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative.ContMDiffCovariantDerivative (actualSeedConnection G E) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  exact NativeActualComplementConnectionRestriction.actualComplementConnection_smooth G E
    (NativeActualUnitaryLocalConnection.globalConnection E.bundle)
    (NativeActualUnitaryLocalConnection.globalConnection_smooth E.bundle)

/-- The exact original finite weighted sum, at every original point/tangent. -/
theorem actualSeedConnection_apply_sum
    (s : ASDConfiguration.Section E) (q : Complement G)
    (hs : MDifferentiableAt (𝓡 4) IF
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    actualSeedConnection G E s q v =
      ∑ a ∈ (actualSeedPartition G E).finsupport q,
        actualSeedPartition G E a q • actualSeedLocalDerivative G E a s q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  change NativeOpenConnectionRestriction.connection E.bundle G.complementOpen
      (NativeActualUnitaryLocalConnection.globalConnection E.bundle) s q v = _
  rw [restrictedSeedConnection_apply_sum E.bundle G.complementOpen s q hs v,
    actualSeedPartition_finsupport G E q]
  apply Finset.sum_congr rfl
  intro a ha
  rw [actualSeedPartition_apply G E a q]
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedDerivative
end
end SeedNativeExactBody02

section SeedNativeExactBody03

/-!
The same original seed unitary frames on the original complement, for EVERY
ambient center. This extends the already verified complement-centered cover
proof to the full index type used by the original seed partition: a center
need not lie in the complement. The domain is exactly the original ambient
unitary nonzero locus pulled back along the original inclusion.

Both total maps are jointly C-infinity in the original pullback topology,
for every original model or physical fiber vector. Their pointwise unitary
maps and inverse identities are literal restrictions of the qualified seed.
No new frame, topology, norm, partition, connection or regularity assumption
is introduced. UNEXECUTED; native induced End/adjoint derivatives remain open.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementSeedPartition NativeActualComplementSeedDerivative


namespace KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedUnitaryCover

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

section OpenCover
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (U : TopologicalSpace.Opens M)
local notation "V" => ((Subtype.val : U → M) *ᵖ B.Fiber)

local instance restrictedFiberBundle : FiberBundle SU2Model V :=
  NativeOpenSectionExtension.openFiberBundle B U
local instance restrictedRealVectorBundle : VectorBundle ℝ SU2Model V :=
  NativeOpenSectionExtension.openRealVectorBundle B U
local instance restrictedSmoothVectorBundle : ContMDiffVectorBundle ∞ SU2Model V (𝓡 4) :=
  NativeOpenSectionExtension.openSmoothVectorBundle B U

private def restrictedDomain (a : M) : TopologicalSpace.Opens U :=
  ⟨{q | q.val ∈ NativeActualAmbientUnitaryCover.domain B a},
    (NativeActualAmbientUnitaryCover.domain B a).isOpen.preimage continuous_subtype_val⟩

private def restrictedCoordinates (a : M) (q : restrictedDomain B U a) :
    B.Fiber q.val.val ≃ₗᵢ[ℂ] SU2Model :=
  NativeActualAmbientUnitaryCover.coordinates B a ⟨q.val.val, q.property⟩

private def restrictedCoordinateMap (a : M) (q : U) : B.Fiber q.val →L[ℂ] SU2Model :=
  NativeActualUnitaryLocalConnection.coordinateMap B a q.val

private def restrictedFrameMap (a : M) (q : U) : SU2Model →L[ℂ] B.Fiber q.val :=
  NativeActualUnitaryLocalConnection.frameMap B a q.val

section GeneralPullbackMap
variable {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  (IX : ModelWithCorners ℝ EX HX)

/-- Used below with the actual frame evaluation; no such premise is an output input. -/
private theorem restrictedTotal_contMDiffAt
    (f : X → U) (a : (x : X) → B.Fiber (f x).val) (x : X)
    (hf : ContMDiffAt IX (𝓡 4) ∞ f x)
    (ha : ContMDiffAt IX IF ∞
      (fun y : X => (⟨(f y).val, a y⟩ : TotalSpace SU2Model B.Fiber)) x) :
    ContMDiffAt IX IF ∞
      (fun y : X => (⟨f y, a y⟩ : TotalSpace SU2Model V)) x := by
  let e := trivializationAt SU2Model B.Fiber (f x).val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have hx : (f x).val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := ((e.contMDiffAt_iff (IM := IX) (IB := 𝓡 4) (n := ∞)
    (f := fun y : X => (⟨(f y).val, a y⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := x) (e.mem_source.mpr hx)).mp ha).2
  apply (ep.contMDiffAt_iff (IM := IX) (IB := 𝓡 4) (n := ∞)
    (f := fun y : X => (⟨f y, a y⟩ : TotalSpace SU2Model V))
    (x₀ := x) (ep.mem_source.mpr hx)).mpr
  exact ⟨hf, hc⟩

end GeneralPullbackMap

private theorem restrictedFrameTotal_contMDiffOn (a : M) :
    ContMDiffOn IF IF ∞
      (fun z : U × SU2Model => (⟨z.1, restrictedFrameMap B U a z.1 z.2⟩ : TotalSpace SU2Model V))
      (Prod.fst ⁻¹' (restrictedDomain B U a : Set U)) := by
  have hi := contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)
  have hp : ContMDiff IF IF ∞ (fun z : U × SU2Model => (z.1.val, z.2)) :=
    (hi.comp contMDiff_fst).prodMk contMDiff_snd
  have hF : ContMDiffOn IF IF ∞
      (fun z : U × SU2Model =>
        (⟨z.1.val, restrictedFrameMap B U a z.1 z.2⟩ : TotalSpace SU2Model B.Fiber))
      (Prod.fst ⁻¹' (restrictedDomain B U a : Set U)) :=
    (NativeActualUnitaryLocalConnection.frameTotal_contMDiffOn B a).comp hp.contMDiffOn
      (fun z hz => hz)
  intro z hz
  have hAt := (hF z hz).contMDiffAt
    (((restrictedDomain B U a).isOpen.preimage continuous_fst).mem_nhds hz)
  exact (restrictedTotal_contMDiffAt B U IF Prod.fst
    (fun y : U × SU2Model => restrictedFrameMap B U a y.1 y.2) z contMDiffAt_fst hAt).contMDiffWithinAt

private theorem restrictedCoordinatesTotal_contMDiffOn (a : M) :
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model V => (z.proj, restrictedCoordinateMap B U a z.proj z.snd))
      (TotalSpace.proj ⁻¹' (restrictedDomain B U a : Set U)) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model B.Fiber z.proj.val
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI : ContMDiffVectorBundle ∞ SU2Model ((inc : U → M) *ᵖ B.Fiber) (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle B U
  let ep := e.pullback inc
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  have he : z.proj.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hp : ContMDiff IF (𝓡 4) ∞ (fun y : TotalSpace SU2Model V => y.proj) :=
    contMDiff_proj V
  have hb := (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).comp hp
  have hc := ((ep.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := z) (ep.mem_source.mpr he)).mp contMDiffAt_id).2
  have hm := (NativeActualUnitaryLocalConnection.matrix_contMDiffAt B a e hz he).comp z
    hb.contMDiffAt
  have hcoeff : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
      (fun y : TotalSpace SU2Model V => restrictedCoordinateMap B U a y.proj y.snd) z := by
    apply (hm.clm_apply hc).congr_of_eventuallyEq
    filter_upwards [hb.continuous.continuousAt (e.open_baseSet.mem_nhds he)] with y hy
    change restrictedCoordinateMap B U a y.proj y.snd =
      restrictedCoordinateMap B U a y.proj
        (e.symmL ℂ y.proj.val (e (⟨y.proj.val, y.snd⟩ : TotalSpace SU2Model B.Fiber)).2)
    have hy' : y.proj.val ∈ e.baseSet := hy
    erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy',
      e.symmL_continuousLinearMapAt hy']
  exact hp.contMDiffAt.prodMk hcoeff

end OpenCover

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

def actualSeedCoordinates (a : Ambient d) (q : actualSeedDomain G E a) :
    E.Fiber q.val ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedCoordinates E.bundle G.complementOpen a q

theorem actualSeedCoordinates_on_domain (a : Ambient d) (q : actualSeedDomain G E a)
    (v : E.Fiber q.val) : actualSeedCoordinateMap G E a q.val v = actualSeedCoordinates G E a q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change NativeActualUnitaryLocalConnection.coordinateMap E.bundle a q.val.val v = _
  have hq : q.val.val ∈ NativeActualAmbientUnitaryCover.domain E.bundle a := q.property
  erw [NativeActualUnitaryLocalConnection.coordinateMap, dif_pos hq]
  rfl

theorem actualSeedFrameMap_on_domain (a : Ambient d) (q : actualSeedDomain G E a) (v : SU2Model) :
    actualSeedFrameMap G E a q.val v = (actualSeedCoordinates G E a q).symm v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change NativeActualUnitaryLocalConnection.frameMap E.bundle a q.val.val v = _
  have hq : q.val.val ∈ NativeActualAmbientUnitaryCover.domain E.bundle a := q.property
  erw [NativeActualUnitaryLocalConnection.frameMap, dif_pos hq]
  rfl

theorem actualSeedFrameMap_coordinateMap (a : Ambient d) (q : Complement G) (hq : q ∈ actualSeedDomain G E a)
    (v : E.Fiber q) : actualSeedFrameMap G E a q (actualSeedCoordinateMap G E a q v) = v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeActualUnitaryLocalConnection.frameMap_coordinateMap E.bundle a q.val hq v

theorem actualSeedCoordinateMap_frameMap (a : Ambient d) (q : Complement G) (hq : q ∈ actualSeedDomain G E a)
    (v : SU2Model) : actualSeedCoordinateMap G E a q (actualSeedFrameMap G E a q v) = v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeActualUnitaryLocalConnection.coordinateMap_frameMap E.bundle a q.val hq v

/-- Joint base/fiber regularity on the actual original pullback total space. -/
theorem actualSeedFrameTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn IF IF ∞
      (fun z : Complement G × SU2Model =>
        (⟨z.1, actualSeedFrameMap G E a z.1 z.2⟩ : TotalSpace SU2Model E.Fiber))
      (Prod.fst ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedFrameTotal_contMDiffOn E.bundle G.complementOpen a

/-- Joint inverse coordinates, not merely smoothness of individual sections. -/
theorem actualSeedCoordinatesTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn IF IF ∞
      (fun z : TotalSpace SU2Model E.Fiber => (z.proj, actualSeedCoordinateMap G E a z.proj z.snd))
      (TotalSpace.proj ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedCoordinatesTotal_contMDiffOn E.bundle G.complementOpen a


end KnotHolonomy.ContractRevision20261027.NativeActualComplementSeedUnitaryCover
end
end SeedNativeExactBody03

section SeedNativeExactBody04

/-!
Direct induced native End and adjoint derivatives for the SAME original seed
connection. The original whole Ambient index, actual seed partition, original
physical fibers, fixed Hom-induced total topologies and half-trace norms are
retained. The existing End/adjoint atlas is used without alteration.

Every local derivative is calculated in the original seed unitary frame and
is glued with exactly the seed weights. Its native commutator identity is
proved by the actual manifold bilinear derivative, then the exact original
weighted formula for the restricted seed connection. No connection, geometry,
regularity, commutator identity or final output is supplied as a new premise.

Proof-repair candidate003 is UNEXECUTED. The original seed derivative8 and
full Ambient cover7 have actual SOURCE passes. Candidate002 failed only at
four missing NormalSpace instances in two local commutator proof bodies;
this candidate supplies the same open complement's actual local compactness.
No strict, external or adoption credit is inferred from these SOURCE events.
This supplies the seed D0 only; shifting to the same final reference C remains
a separate construction, as do full-cover axis regularity, Raw and weighted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementSeedPartition NativeActualComplementSeedDerivative
open NativeActualComplementSeedUnitaryCover NativeActualComplementUnitaryCover
open NativeActualBoundaryAdjointFrame NativeActualEndConjugationTransitions
open NativeActualEndLocalCoordinates NativeActualFixedEndCharts NativeActualEndAdjointGeometry


namespace KnotHolonomy.ContractRevision20261027.NativeActualSeedInducedConnections

/- The private calculus lemma is instantiated below with the actual seed
coordinates and frames. None of these premises is an input of the outputs. -/
section FlatLocalCalculus
universe uE uH uM uF uV
variable {EM : Type uE} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type uH} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private def flatCoefficients (c : (x : M) → V x →L[ℝ] F)
    (σ : (x : M) → V x) (x : M) : F := c x (σ x)

private def flatDerivative (c : (x : M) → V x →L[ℝ] F)
    (f : (x : M) → F →L[ℝ] V x) (σ : (x : M) → V x) (x : M) :
    TangentSpace I x →L[ℝ] V x :=
  (f x).comp (mvfderiv I (flatCoefficients c σ) x)

private theorem flatCoefficients_mdifferentiableAt
    (U : TopologicalSpace.Opens M) (c : (x : M) → V x →L[ℝ] F)
    (hc : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F V => (p.proj, c p.proj p.snd))
      (TotalSpace.proj ⁻¹' (U : Set M)))
    (σ : (x : M) → V x) {x : M} (hx : x ∈ U)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (flatCoefficients c σ) x := by
  have h := ((hc (⟨x, σ x⟩ : TotalSpace F V) hx).contMDiffAt
    ((U.isOpen.preimage (FiberBundle.continuous_proj F V)).mem_nhds hx)).mdifferentiableAt
      (by simp)
  exact (h.comp x hσ).snd

private theorem flatCoefficients_contMDiffOn
    (U : TopologicalSpace.Opens M) (c : (x : M) → V x →L[ℝ] F)
    (hc : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F V => (p.proj, c p.proj p.snd))
      (TotalSpace.proj ⁻¹' (U : Set M)))
    (σ : (x : M) → V x)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) U) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (flatCoefficients c σ) U := by
  intro x hx
  have h := (hc (⟨x, σ x⟩ : TotalSpace F V) hx).contMDiffAt
    ((U.isOpen.preimage (FiberBundle.continuous_proj F V)).mem_nhds hx)
  exact ((h.comp x ((hσ x hx).contMDiffAt (U.isOpen.mem_nhds hx))).snd).contMDiffWithinAt

private theorem flatDerivative_laws
    (U : TopologicalSpace.Opens M) (c : (x : M) → V x →L[ℝ] F)
    (f : (x : M) → F →L[ℝ] V x)
    (hc : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F V => (p.proj, c p.proj p.snd))
      (TotalSpace.proj ⁻¹' (U : Set M)))
    (hi : ∀ (x : M), x ∈ U → ∀ v : V x, f x (c x v) = v) :
    IsCovariantDerivativeOn F (flatDerivative (I := I) c f) U where
  add := by
    intro σ τ x hσ hτ hx
    have heq : flatCoefficients c (σ + τ) = flatCoefficients c σ + flatCoefficients c τ := by
      funext y
      exact map_add (c y) (σ y) (τ y)
    simp only [flatDerivative, heq,
      mvfderiv_add (flatCoefficients_mdifferentiableAt U c hc σ hx hσ)
        (flatCoefficients_mdifferentiableAt U c hc τ hx hτ), ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g x hσ hg hx
    have heq : flatCoefficients c (g • σ) = g • flatCoefficients c σ := by
      funext y
      exact map_smul (c y) (g y) (σ y)
    simp only [flatDerivative, heq,
      mvfderiv_smul hg (flatCoefficients_mdifferentiableAt U c hc σ hx hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul]
    rw [show f x (flatCoefficients c σ x) = σ x from hi x hx (σ x)]

private theorem flatDerivative_smooth [FiniteDimensional ℝ EM]
    (U : TopologicalSpace.Opens M) (c : (x : M) → V x →L[ℝ] F)
    (f : (x : M) → F →L[ℝ] V x)
    (hc : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F V => (p.proj, c p.proj p.snd))
      (TotalSpace.proj ⁻¹' (U : Set M)))
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : M × F => (⟨p.1, f p.1 p.2⟩ : TotalSpace F V))
      (Prod.fst ⁻¹' (U : Set M))) :
    ContMDiffCovariantDerivativeOn F ∞ (flatDerivative (I := I) c f) U := by
  refine ⟨?_⟩
  intro σ hσ
  have hcoeff := flatCoefficients_contMDiffOn U c hc σ (by simpa using hσ)
  have hd := KnotHolonomy.Dots.Development.FlatCorrespondence.native_mvfderiv_evaluation_contMDiffOn
    I U U.isOpen (flatCoefficients c σ) hcoeff
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hvalue := hf.comp (hp.contMDiffOn.prodMk hd) (fun z hz => hz)
  exact NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    U U.isOpen (flatDerivative (I := I) c f σ) hvalue

end FlatLocalCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

section ActualFiberAliases
variable {G}
private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev EndF := ASDWeightedGauge.EndFiber E
private abbrev AdjF := ASDAdjoint.Fiber E
private abbrev EndTotal := TotalSpace Frob (EndF E)
private abbrev AdjTotal := TotalSpace Adj (AdjF E)
private abbrev VTotal := TotalSpace SU2Model E.Fiber
private abbrev ROp := SU2Model →L[ℝ] SU2Model
end ActualFiberAliases
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

local instance : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
local instance : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
local instance : letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
local instance : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
local instance : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
local instance : letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E

def actualSeedEndCoordinatesL (a : Ambient d) (q : Complement G) : EndF E q →L[ℝ] Frob := by
  classical
  exact if hq : q ∈ actualSeedDomain G E a then
    ((actualFrobeniusConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    else 0

def actualSeedEndFrameL (a : Ambient d) (q : Complement G) : Frob →L[ℝ] EndF E q := by
  classical
  exact if hq : q ∈ actualSeedDomain G E a then
    ((actualFrobeniusConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    else 0

private theorem seedEndCoordinates_frame (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : Frob) :
    actualSeedEndCoordinatesL G E a q (actualSeedEndFrameL G E a q T) = T := by
  simp only [actualSeedEndCoordinatesL, actualSeedEndFrameL, dif_pos hq]
  exact (actualFrobeniusConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).apply_symm_apply T

private theorem seedEndFrame_coordinates (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : EndF E q) :
    actualSeedEndFrameL G E a q (actualSeedEndCoordinatesL G E a q T) = T := by
  simp only [actualSeedEndCoordinatesL, actualSeedEndFrameL, dif_pos hq]
  exact (actualFrobeniusConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).symm_apply_apply T

def actualSeedAdjointCoordinatesL (a : Ambient d) (q : Complement G) : AdjF E q →L[ℝ] Adj := by
  classical
  exact if hq : q ∈ actualSeedDomain G E a then
    (actualAdjointConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).toContinuousLinearEquiv.toContinuousLinearMap
    else 0

def actualSeedAdjointFrameL (a : Ambient d) (q : Complement G) : Adj →L[ℝ] AdjF E q := by
  classical
  exact if hq : q ∈ actualSeedDomain G E a then
    (actualAdjointConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    else 0

private theorem seedAdjointCoordinates_frame (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : Adj) :
    actualSeedAdjointCoordinatesL G E a q (actualSeedAdjointFrameL G E a q T) = T := by
  simp only [actualSeedAdjointCoordinatesL, actualSeedAdjointFrameL, dif_pos hq]
  exact (actualAdjointConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).apply_symm_apply T

private theorem seedAdjointFrame_coordinates (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : AdjF E q) :
    actualSeedAdjointFrameL G E a q (actualSeedAdjointCoordinatesL G E a q T) = T := by
  simp only [actualSeedAdjointCoordinatesL, actualSeedAdjointFrameL, dif_pos hq]
  exact (actualAdjointConjugation (actualSeedCoordinates G E a ⟨q, hq⟩)).symm_apply_apply T

/-- The actual seed-model to existing-chart-model transition. -/
private def seedToChart (a : Ambient d) (b q : Complement G) : ROp :=
  ((actualCoordinateMap G E b q).comp (actualSeedFrameMap G E a q)).restrictScalars ℝ

private def chartToSeed (a : Ambient d) (b q : Complement G) : ROp :=
  ((actualSeedCoordinateMap G E a q).comp (actualFrameMap G E b q)).restrictScalars ℝ

private theorem seedToChart_on_domain (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) :
    seedToChart G E a b q =
      (((actualSeedCoordinates G E a ⟨q, ha⟩).symm.trans
        (actualCoordinates G E b ⟨q, hb⟩)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  change actualCoordinateMap G E b q (actualSeedFrameMap G E a q v) = _
  rw [actualSeedFrameMap_on_domain G E a ⟨q, ha⟩ v,
    actualCoordinates_on_domain G E b ⟨q, hb⟩]
  rfl

private theorem chartToSeed_on_domain (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) :
    chartToSeed G E a b q =
      (((actualCoordinates G E b ⟨q, hb⟩).symm.trans
        (actualSeedCoordinates G E a ⟨q, ha⟩)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  change actualSeedCoordinateMap G E a q (actualFrameMap G E b q v) = _
  rw [actualFrameMap_on_domain G E b ⟨q, hb⟩ v,
    actualSeedCoordinates_on_domain G E a ⟨q, ha⟩]
  rfl

private theorem seedToChart_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ROp) ∞ (seedToChart G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  have hframe := ((actualSeedFrameTotal_contMDiffOn G E a) (q, w) hq.1).contMDiffAt
    (((actualSeedDomain G E a).isOpen.preimage continuous_fst).mem_nhds hq.1)
  have hsection : ContMDiffAt (𝓡 4) IF ∞
      (fun r : Complement G => (⟨r, actualSeedFrameMap G E a r w⟩ : VTotal E)) q :=
    hframe.comp q (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcoords := ((actualCoordinatesTotal_contMDiffOn G E b)
    (⟨q, actualSeedFrameMap G E a q w⟩ : VTotal E) hq.2).contMDiffAt
      (((actualDomain G E b).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hq.2)
  exact (hcoords.comp q hsection).snd

private theorem chartToSeed_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ROp) ∞ (chartToSeed G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  have hframe := ((actualFrameTotal_contMDiffOn G E b) (q, w) hq.2).contMDiffAt
    (((actualDomain G E b).isOpen.preimage continuous_fst).mem_nhds hq.2)
  have hsection : ContMDiffAt (𝓡 4) IF ∞
      (fun r : Complement G => (⟨r, actualFrameMap G E b r w⟩ : VTotal E)) q :=
    hframe.comp q (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcoords := ((actualSeedCoordinatesTotal_contMDiffOn G E a)
    (⟨q, actualFrameMap G E b q w⟩ : VTotal E) hq.1).contMDiffAt
      (((actualSeedDomain G E a).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds hq.1)
  exact (hcoords.comp q hsection).snd

private def seedEndToChart (a : Ambient d) (b q : Complement G) : Frob →L[ℝ] Frob :=
  actualEndModelRetraction.comp
    (((seedToChart G E a b q).postcomp SU2Model).comp
      (((chartToSeed G E a b q).precomp SU2Model).comp actualEndModelInclusion))

private theorem seedEndToChart_eq (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : Frob) :
    seedEndToChart G E a b q T = actualEndCoordinatesL G E b q (actualSeedEndFrameL G E a q T) := by
  have h : (seedToChart G E a b q).comp
      ((actualEndModelInclusion T).comp (chartToSeed G E a b q)) =
        actualEndModelInclusion (actualEndCoordinatesL G E b q (actualSeedEndFrameL G E a q T)) := by
    rw [seedToChart_on_domain G E a b q ha hb, chartToSeed_on_domain G E a b q ha hb]
    apply ContinuousLinearMap.ext
    intro v
    simp only [actualEndCoordinatesL, actualEndFrameL,
      actualSeedEndCoordinatesL, actualSeedEndFrameL, dif_pos ha, dif_pos hb]
    rfl
  change actualEndModelRetraction ((seedToChart G E a b q).comp
    ((actualEndModelInclusion T).comp (chartToSeed G E a b q))) = _
  rw [h, actualEndModelRetraction_inclusion]

private theorem seedEndToChart_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Frob →L[ℝ] Frob) ∞ (seedEndToChart G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hl := seedToChart_contMDiffOn G E a b
  have hr := chartToSeed_contMDiffOn G E a b
  exact contMDiffOn_const.clm_comp
    ((hl.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hr.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

private def seedEndFromChart (a : Ambient d) (b q : Complement G) : Frob →L[ℝ] Frob :=
  actualEndModelRetraction.comp
    (((chartToSeed G E a b q).postcomp SU2Model).comp
      (((seedToChart G E a b q).precomp SU2Model).comp actualEndModelInclusion))

private theorem seedEndFromChart_eq (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : Frob) :
    seedEndFromChart G E a b q T = actualSeedEndCoordinatesL G E a q (actualEndFrameL G E b q T) := by
  have h : (chartToSeed G E a b q).comp
      ((actualEndModelInclusion T).comp (seedToChart G E a b q)) =
        actualEndModelInclusion (actualSeedEndCoordinatesL G E a q (actualEndFrameL G E b q T)) := by
    rw [chartToSeed_on_domain G E a b q ha hb, seedToChart_on_domain G E a b q ha hb]
    apply ContinuousLinearMap.ext
    intro v
    simp only [actualEndCoordinatesL, actualEndFrameL,
      actualSeedEndCoordinatesL, actualSeedEndFrameL, dif_pos ha, dif_pos hb]
    rfl
  change actualEndModelRetraction ((chartToSeed G E a b q).comp
    ((actualEndModelInclusion T).comp (seedToChart G E a b q))) = _
  rw [h, actualEndModelRetraction_inclusion]

private theorem seedEndFromChart_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Frob →L[ℝ] Frob) ∞ (seedEndFromChart G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hl := chartToSeed_contMDiffOn G E a b
  have hr := seedToChart_contMDiffOn G E a b
  exact contMDiffOn_const.clm_comp
    ((hl.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hr.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

private theorem seedEndCoordinates_in_chart (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : EndF E q) :
    actualSeedEndCoordinatesL G E a q T =
      seedEndFromChart G E a b q (actualEndCoordinatesL G E b q T) := by
  rw [seedEndFromChart_eq G E a b q ha hb,
    actualEndFrame_coordinates G E b q hb T]

private def seedAdjointToChart (a : Ambient d) (b q : Complement G) : Adj →L[ℝ] Adj :=
  actualAdjointModelRetraction.comp
    (((seedToChart G E a b q).postcomp SU2Model).comp
      (((chartToSeed G E a b q).precomp SU2Model).comp (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model)))

private theorem seedAdjointToChart_eq (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : Adj) :
    seedAdjointToChart G E a b q T = actualAdjointCoordinatesL G E b q (actualSeedAdjointFrameL G E a q T) := by
  have h : (seedToChart G E a b q).comp
      (((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) T).comp (chartToSeed G E a b q)) =
        (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (actualAdjointCoordinatesL G E b q (actualSeedAdjointFrameL G E a q T)) := by
    rw [seedToChart_on_domain G E a b q ha hb, chartToSeed_on_domain G E a b q ha hb]
    apply ContinuousLinearMap.ext
    intro v
    simp only [actualAdjointCoordinatesL, actualAdjointFrameL,
      actualSeedAdjointCoordinatesL, actualSeedAdjointFrameL, dif_pos ha, dif_pos hb]
    rfl
  change actualAdjointModelRetraction ((seedToChart G E a b q).comp
    (((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) T).comp (chartToSeed G E a b q))) = _
  rw [h, actualAdjointModelRetraction_inclusion]

private theorem seedAdjointToChart_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Adj →L[ℝ] Adj) ∞ (seedAdjointToChart G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hl := seedToChart_contMDiffOn G E a b
  have hr := chartToSeed_contMDiffOn G E a b
  exact contMDiffOn_const.clm_comp
    ((hl.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hr.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

private def seedAdjointFromChart (a : Ambient d) (b q : Complement G) : Adj →L[ℝ] Adj :=
  actualAdjointModelRetraction.comp
    (((chartToSeed G E a b q).postcomp SU2Model).comp
      (((seedToChart G E a b q).precomp SU2Model).comp (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model)))

private theorem seedAdjointFromChart_eq (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : Adj) :
    seedAdjointFromChart G E a b q T = actualSeedAdjointCoordinatesL G E a q (actualAdjointFrameL G E b q T) := by
  have h : (chartToSeed G E a b q).comp
      (((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) T).comp (seedToChart G E a b q)) =
        (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (actualSeedAdjointCoordinatesL G E a q (actualAdjointFrameL G E b q T)) := by
    rw [chartToSeed_on_domain G E a b q ha hb, seedToChart_on_domain G E a b q ha hb]
    apply ContinuousLinearMap.ext
    intro v
    simp only [actualAdjointCoordinatesL, actualAdjointFrameL,
      actualSeedAdjointCoordinatesL, actualSeedAdjointFrameL, dif_pos ha, dif_pos hb]
    rfl
  change actualAdjointModelRetraction ((chartToSeed G E a b q).comp
    (((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) T).comp (seedToChart G E a b q))) = _
  rw [h, actualAdjointModelRetraction_inclusion]

private theorem seedAdjointFromChart_contMDiffOn (a : Ambient d) (b : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Adj →L[ℝ] Adj) ∞ (seedAdjointFromChart G E a b)
      ((actualSeedDomain G E a : Set (Complement G)) ∩ actualDomain G E b) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hl := chartToSeed_contMDiffOn G E a b
  have hr := seedToChart_contMDiffOn G E a b
  exact contMDiffOn_const.clm_comp
    ((hl.clm_postcomp (F₁ := SU2Model)).clm_comp
      ((hr.clm_precomp (F₃ := SU2Model)).clm_comp contMDiffOn_const))

private theorem seedAdjointCoordinates_in_chart (a : Ambient d) (b q : Complement G)
    (ha : q ∈ actualSeedDomain G E a) (hb : q ∈ actualDomain G E b) (T : AdjF E q) :
    actualSeedAdjointCoordinatesL G E a q T =
      seedAdjointFromChart G E a b q (actualAdjointCoordinatesL G E b q T) := by
  rw [seedAdjointFromChart_eq G E a b q ha hb,
    actualAdjointFrame_coordinates G E b q hb T]

private theorem seedEndCoordinatesTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Frob)) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun p : EndTotal E => (p.proj, actualSeedEndCoordinatesL G E a p.proj p.snd))
      (TotalSpace.proj ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let b := p.proj
  let e := actualEndTrivialization G E b
  letI : MemTrivializationAtlas e := ⟨⟨b, rfl⟩⟩
  have hb : p.proj ∈ actualDomain G E b := actualDomain_self G E b
  have hbase : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Frob)) (𝓡 4) ∞
      (fun r : EndTotal E => r.proj) p := (contMDiff_proj (EndF E)).contMDiffAt
  have hmodel := ((e.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, Frob)) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := p) (e.mem_source.mpr hb)).mp contMDiffAt_id).2
  have hfamily := ((seedEndFromChart_contMDiffOn G E a b) p.proj ⟨hp, hb⟩).contMDiffAt
    (((actualSeedDomain G E a).isOpen.inter (actualDomain G E b).isOpen).mem_nhds ⟨hp, hb⟩)
  have hcoeff := (hfamily.comp p hbase).clm_apply hmodel
  refine hbase.prodMk ?_
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt ((actualSeedDomain G E a).isOpen.mem_nhds hp),
    hbase.continuousAt ((actualDomain G E b).isOpen.mem_nhds hb)] with r hrA hrB
  change actualSeedEndCoordinatesL G E a r.proj r.snd =
    seedEndFromChart G E a b r.proj (actualEndCoordinatesL G E b r.proj r.snd)
  exact seedEndCoordinates_in_chart G E a b r.proj hrA hrB r.snd

private theorem seedEndFrameTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Frob)) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun p : Complement G × Frob =>
        (⟨p.1, actualSeedEndFrameL G E a p.1 p.2⟩ : EndTotal E))
      (Prod.fst ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let b := p.1
  let e := actualEndTrivialization G E b
  letI : MemTrivializationAtlas e := ⟨⟨b, rfl⟩⟩
  have hb : p.1 ∈ actualDomain G E b := actualDomain_self G E b
  have hbase : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Frob)) (𝓡 4) ∞
      (Prod.fst : Complement G × Frob → Complement G) p := contMDiffAt_fst
  have hfamily := ((seedEndToChart_contMDiffOn G E a b) p.1 ⟨hp, hb⟩).contMDiffAt
    (((actualSeedDomain G E a).isOpen.inter (actualDomain G E b).isOpen).mem_nhds ⟨hp, hb⟩)
  have hcoeff := (hfamily.comp p hbase).clm_apply
    (contMDiffAt_snd : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Frob)) 𝓘(ℝ, Frob) ∞
      (Prod.snd : Complement G × Frob → Frob) p)
  apply (e.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, Frob)) (IB := 𝓡 4) (n := ∞)
    (f := fun r : Complement G × Frob =>
      (⟨r.1, actualSeedEndFrameL G E a r.1 r.2⟩ : EndTotal E))
    (x₀ := p) (e.mem_source.mpr hb)).mpr
  refine ⟨hbase, ?_⟩
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt ((actualSeedDomain G E a).isOpen.mem_nhds hp),
    hbase.continuousAt ((actualDomain G E b).isOpen.mem_nhds hb)] with r hrA hrB
  change actualEndCoordinatesL G E b r.1 (actualSeedEndFrameL G E a r.1 r.2) =
    seedEndToChart G E a b r.1 r.2
  exact (seedEndToChart_eq G E a b r.1 hrA hrB r.2).symm

/-- The flat native derivative in the original seed frame for EVERY ambient center. -/
def actualSeedEndLocalDerivative (a : Ambient d) (T : (q : Complement G) → EndF E q)
    (q : Complement G) : TangentSpace (𝓡 4) q →L[ℝ] EndF E q :=
  (actualSeedEndFrameL G E a q).comp
    (mvfderiv (𝓡 4) (fun r => actualSeedEndCoordinatesL G E a r (T r)) q)

private theorem seedEndLocalDerivative_laws (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    IsCovariantDerivativeOn Frob (actualSeedEndLocalDerivative G E a)
      (actualSeedDomain G E a) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact flatDerivative_laws (actualSeedDomain G E a)
    (actualSeedEndCoordinatesL G E a) (actualSeedEndFrameL G E a)
    (seedEndCoordinatesTotal_contMDiffOn G E a)
    (fun q hq T => seedEndFrame_coordinates G E a q hq T)

private theorem seedEndLocalDerivative_smooth (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffCovariantDerivativeOn Frob ∞ (actualSeedEndLocalDerivative G E a)
      (actualSeedDomain G E a) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact flatDerivative_smooth (actualSeedDomain G E a)
    (actualSeedEndCoordinatesL G E a) (actualSeedEndFrameL G E a)
    (seedEndCoordinatesTotal_contMDiffOn G E a)
    (seedEndFrameTotal_contMDiffOn G E a)

/-- The same full Ambient-index seed partition, in the original physical fiber. -/
def actualSeedEndConnection :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative (𝓡 4) Frob (EndF E) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeSmoothConnectionGluing.connection (actualSeedPartition G E)
    (fun a => (actualSeedDomain G E a : Set (Complement G)))
    (actualSeedPartition_subordinate G E) (actualSeedEndLocalDerivative G E)
    (seedEndLocalDerivative_laws G E)

private theorem seedEndConnection_smooth :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    CovariantDerivative.ContMDiffCovariantDerivative (actualSeedEndConnection G E) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeSmoothConnectionGluing.connection_smooth (actualSeedPartition G E)
    (fun a => (actualSeedDomain G E a : Set (Complement G)))
    (actualSeedPartition_subordinate G E) (actualSeedEndLocalDerivative G E)
    (seedEndLocalDerivative_laws G E) (fun a => (actualSeedDomain G E a).isOpen)
    (seedEndLocalDerivative_smooth G E)

private theorem seedEndConnection_apply_sum (T : (q : Complement G) → EndF E q)
    (q : Complement G) (v : TangentSpace (𝓡 4) q) :
    actualSeedEndConnection G E T q v =
      ∑ a ∈ (actualSeedPartition G E).finsupport q,
        actualSeedPartition G E a q • actualSeedEndLocalDerivative G E a T q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change (∑ a ∈ (actualSeedPartition G E).finsupport q,
    actualSeedPartition G E a q • actualSeedEndLocalDerivative G E a T q) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

private theorem seedAdjointCoordinatesTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Adj)) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun p : AdjTotal E => (p.proj, actualSeedAdjointCoordinatesL G E a p.proj p.snd))
      (TotalSpace.proj ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let b := p.proj
  let e := actualAdjointTrivialization G E b
  letI : MemTrivializationAtlas e := ⟨⟨b, rfl⟩⟩
  have hb : p.proj ∈ actualDomain G E b := actualDomain_self G E b
  have hbase : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Adj)) (𝓡 4) ∞
      (fun r : AdjTotal E => r.proj) p := (contMDiff_proj (AdjF E)).contMDiffAt
  have hmodel := ((e.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, Adj)) (IB := 𝓡 4) (n := ∞)
    (f := id) (x₀ := p) (e.mem_source.mpr hb)).mp contMDiffAt_id).2
  have hfamily := ((seedAdjointFromChart_contMDiffOn G E a b) p.proj ⟨hp, hb⟩).contMDiffAt
    (((actualSeedDomain G E a).isOpen.inter (actualDomain G E b).isOpen).mem_nhds ⟨hp, hb⟩)
  have hcoeff := (hfamily.comp p hbase).clm_apply hmodel
  refine hbase.prodMk ?_
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt ((actualSeedDomain G E a).isOpen.mem_nhds hp),
    hbase.continuousAt ((actualDomain G E b).isOpen.mem_nhds hb)] with r hrA hrB
  change actualSeedAdjointCoordinatesL G E a r.proj r.snd =
    seedAdjointFromChart G E a b r.proj (actualAdjointCoordinatesL G E b r.proj r.snd)
  exact seedAdjointCoordinates_in_chart G E a b r.proj hrA hrB r.snd

private theorem seedAdjointFrameTotal_contMDiffOn (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Adj)) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun p : Complement G × Adj =>
        (⟨p.1, actualSeedAdjointFrameL G E a p.1 p.2⟩ : AdjTotal E))
      (Prod.fst ⁻¹' (actualSeedDomain G E a : Set (Complement G))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let b := p.1
  let e := actualAdjointTrivialization G E b
  letI : MemTrivializationAtlas e := ⟨⟨b, rfl⟩⟩
  have hb : p.1 ∈ actualDomain G E b := actualDomain_self G E b
  have hbase : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Adj)) (𝓡 4) ∞
      (Prod.fst : Complement G × Adj → Complement G) p := contMDiffAt_fst
  have hfamily := ((seedAdjointToChart_contMDiffOn G E a b) p.1 ⟨hp, hb⟩).contMDiffAt
    (((actualSeedDomain G E a).isOpen.inter (actualDomain G E b).isOpen).mem_nhds ⟨hp, hb⟩)
  have hcoeff := (hfamily.comp p hbase).clm_apply
    (contMDiffAt_snd : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Adj)) 𝓘(ℝ, Adj) ∞
      (Prod.snd : Complement G × Adj → Adj) p)
  apply (e.contMDiffAt_iff
    (IM := (𝓡 4).prod 𝓘(ℝ, Adj)) (IB := 𝓡 4) (n := ∞)
    (f := fun r : Complement G × Adj =>
      (⟨r.1, actualSeedAdjointFrameL G E a r.1 r.2⟩ : AdjTotal E))
    (x₀ := p) (e.mem_source.mpr hb)).mpr
  refine ⟨hbase, ?_⟩
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt ((actualSeedDomain G E a).isOpen.mem_nhds hp),
    hbase.continuousAt ((actualDomain G E b).isOpen.mem_nhds hb)] with r hrA hrB
  change actualAdjointCoordinatesL G E b r.1 (actualSeedAdjointFrameL G E a r.1 r.2) =
    seedAdjointToChart G E a b r.1 r.2
  exact (seedAdjointToChart_eq G E a b r.1 hrA hrB r.2).symm

/-- The flat native derivative in the original seed frame for EVERY ambient center. -/
def actualSeedAdjointLocalDerivative (a : Ambient d) (T : (q : Complement G) → AdjF E q)
    (q : Complement G) : TangentSpace (𝓡 4) q →L[ℝ] AdjF E q :=
  (actualSeedAdjointFrameL G E a q).comp
    (mvfderiv (𝓡 4) (fun r => actualSeedAdjointCoordinatesL G E a r (T r)) q)

private theorem seedAdjointLocalDerivative_laws (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    IsCovariantDerivativeOn Adj (actualSeedAdjointLocalDerivative G E a)
      (actualSeedDomain G E a) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact flatDerivative_laws (actualSeedDomain G E a)
    (actualSeedAdjointCoordinatesL G E a) (actualSeedAdjointFrameL G E a)
    (seedAdjointCoordinatesTotal_contMDiffOn G E a)
    (fun q hq T => seedAdjointFrame_coordinates G E a q hq T)

private theorem seedAdjointLocalDerivative_smooth (a : Ambient d) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ContMDiffCovariantDerivativeOn Adj ∞ (actualSeedAdjointLocalDerivative G E a)
      (actualSeedDomain G E a) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact flatDerivative_smooth (actualSeedDomain G E a)
    (actualSeedAdjointCoordinatesL G E a) (actualSeedAdjointFrameL G E a)
    (seedAdjointCoordinatesTotal_contMDiffOn G E a)
    (seedAdjointFrameTotal_contMDiffOn G E a)

/-- The same full Ambient-index seed partition, in the original physical fiber. -/
def actualSeedAdjointConnection :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative (𝓡 4) Adj (AdjF E) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeSmoothConnectionGluing.connection (actualSeedPartition G E)
    (fun a => (actualSeedDomain G E a : Set (Complement G)))
    (actualSeedPartition_subordinate G E) (actualSeedAdjointLocalDerivative G E)
    (seedAdjointLocalDerivative_laws G E)

private theorem seedAdjointConnection_smooth :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    CovariantDerivative.ContMDiffCovariantDerivative (actualSeedAdjointConnection G E) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact NativeSmoothConnectionGluing.connection_smooth (actualSeedPartition G E)
    (fun a => (actualSeedDomain G E a : Set (Complement G)))
    (actualSeedPartition_subordinate G E) (actualSeedAdjointLocalDerivative G E)
    (seedAdjointLocalDerivative_laws G E) (fun a => (actualSeedDomain G E a).isOpen)
    (seedAdjointLocalDerivative_smooth G E)

private theorem seedAdjointConnection_apply_sum (T : (q : Complement G) → AdjF E q)
    (q : Complement G) (v : TangentSpace (𝓡 4) q) :
    actualSeedAdjointConnection G E T q v =
      ∑ a ∈ (actualSeedPartition G E).finsupport q,
        actualSeedPartition G E a q • actualSeedAdjointLocalDerivative G E a T q v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  change (∑ a ∈ (actualSeedPartition G E).finsupport q,
    actualSeedPartition G E a q • actualSeedAdjointLocalDerivative G E a T q) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

private def physicalEndInclusion (q : Complement G) :
    EndF E q →L[ℝ] (E.Fiber q →L[ℝ] E.Fiber q) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ (E.Fiber q) (E.Fiber q) ℝ ℝ).toContinuousLinearMap.comp
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).toContinuousLinearMap.restrictScalars ℝ)

private def physicalAdjointInclusion (q : Complement G) :
    AdjF E q →L[ℝ] (E.Fiber q →L[ℝ] E.Fiber q) :=
  ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)

private theorem seedEndCoordinate_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : EndF E q) (v : E.Fiber q) :
    actualEndModelInclusion (actualSeedEndCoordinatesL G E a q T) (actualSeedCoordinateMap G E a q v) =
      actualSeedCoordinateMap G E a q (physicalEndInclusion G E q T v) := by
  rw [actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ (physicalEndInclusion G E q T v)]
  simp only [actualSeedEndCoordinatesL, dif_pos hq]
  change (actualSeedCoordinates G E a ⟨q, hq⟩)
      (physicalEndInclusion G E q T ((actualSeedCoordinates G E a ⟨q, hq⟩).symm
        ((actualSeedCoordinates G E a ⟨q, hq⟩) v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem seedEndFrame_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : Frob) (v : E.Fiber q) :
    physicalEndInclusion G E q (actualSeedEndFrameL G E a q T) v =
      actualSeedFrameMap G E a q (actualEndModelInclusion T (actualSeedCoordinateMap G E a q v)) := by
  rw [actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualSeedFrameMap_on_domain G E a ⟨q, hq⟩]
  simp only [actualSeedEndFrameL, dif_pos hq]
  rfl

private theorem seedEndFrame_coordinate_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : EndF E q) (w : SU2Model) :
    actualSeedFrameMap G E a q (actualEndModelInclusion (actualSeedEndCoordinatesL G E a q T) w) =
      physicalEndInclusion G E q T (actualSeedFrameMap G E a q w) := by
  rw [actualSeedFrameMap_on_domain G E a ⟨q, hq⟩,
    actualSeedFrameMap_on_domain G E a ⟨q, hq⟩ w]
  simp only [actualSeedEndCoordinatesL, dif_pos hq]
  change (actualSeedCoordinates G E a ⟨q, hq⟩).symm
      ((actualSeedCoordinates G E a ⟨q, hq⟩)
        (physicalEndInclusion G E q T ((actualSeedCoordinates G E a ⟨q, hq⟩).symm w))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Pointwise local commutator, for every section differentiable at the point. -/
private theorem seedEndLocalDerivative_commutator
    (a : Ambient d) (T : (q : Complement G) → EndF E q)
    (s : ASDConfiguration.Section E) (q : Complement G) (hq : q ∈ actualSeedDomain G E a) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Frob))
      (fun r => (⟨r, T r⟩ : EndTotal E)) q →
    MDifferentiableAt (𝓡 4) IF (fun r => (⟨r, s r⟩ : VTotal E)) q →
    ∀ v : TangentSpace (𝓡 4) q,
      physicalEndInclusion G E q (actualSeedEndLocalDerivative G E a T q v) (s q) =
        actualSeedLocalDerivative G E a (fun r => physicalEndInclusion G E r (T r) (s r)) q v -
          physicalEndInclusion G E q (T q) (actualSeedLocalDerivative G E a s q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro hT hs v
  have hTc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Frob)
      (fun r => actualSeedEndCoordinatesL G E a r (T r)) q :=
    flatCoefficients_mdifferentiableAt (actualSeedDomain G E a)
      (actualSeedEndCoordinatesL G E a) (seedEndCoordinatesTotal_contMDiffOn G E a) T hq hT
  have hsc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (actualSeedCoefficients G E a s) q :=
    flatCoefficients_mdifferentiableAt (actualSeedDomain G E a)
      (fun r => (actualSeedCoordinateMap G E a r).restrictScalars ℝ)
      (actualSeedCoordinatesTotal_contMDiffOn G E a) s hq hs
  have he : (fun r => actualSeedCoordinateMap G E a r (physicalEndInclusion G E r (T r) (s r))) =ᶠ[𝓝 q]
      (fun r => actualEndModelInclusion (actualSeedEndCoordinatesL G E a r (T r))
        (actualSeedCoefficients G E a s r)) := by
    filter_upwards [(actualSeedDomain G E a).isOpen.mem_nhds hq] with r hr
    exact (seedEndCoordinate_action G E a r hr (T r) (s r)).symm
  have hb := NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_bilinear
    actualEndModelInclusion (fun r => actualSeedEndCoordinatesL G E a r (T r))
    (actualSeedCoefficients G E a s) q hTc hsc v
  have hd := (congrArg (fun L => L v)
    (NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_congr he)).trans hb
  have hplus :
      actualSeedLocalDerivative G E a (fun r => physicalEndInclusion G E r (T r) (s r)) q v =
        physicalEndInclusion G E q (T q) (actualSeedLocalDerivative G E a s q v) +
          physicalEndInclusion G E q (actualSeedEndLocalDerivative G E a T q v) (s q) := by
    change actualSeedFrameMap G E a q
        (mvfderiv (𝓡 4) (fun r => actualSeedCoordinateMap G E a r
          (physicalEndInclusion G E r (T r) (s r))) q v) =
      physicalEndInclusion G E q (T q)
        (actualSeedFrameMap G E a q (mvfderiv (𝓡 4) (actualSeedCoefficients G E a s) q v)) +
      physicalEndInclusion G E q
        (actualSeedEndFrameL G E a q
          (mvfderiv (𝓡 4) (fun r => actualSeedEndCoordinatesL G E a r (T r)) q v)) (s q)
    rw [hd, map_add, seedEndFrame_coordinate_action G E a q hq]
    apply congrArg (fun w : E.Fiber q =>
      physicalEndInclusion G E q (T q)
        (actualSeedFrameMap G E a q (mvfderiv (𝓡 4) (actualSeedCoefficients G E a s) q v)) + w)
    exact (seedEndFrame_action G E a q hq
      (mvfderiv (𝓡 4) (fun r => actualSeedEndCoordinatesL G E a r (T r)) q v) (s q)).symm
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm]
  exact hplus.symm

/-- Actual native induced End connection for the SAME restricted seed A0. -/
def actualSeedNativeEndConnection :
    ASDWeightedGauge.NativeEndConnection E (actualEndGeometry G E) (actualSeedConnection G E) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  refine ⟨actualSeedEndConnection G E, seedEndConnection_smooth G E, ?_⟩
  intro T s hT hs q v
  have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun r => (⟨r, T r⟩ : EndTotal E)) := hT
  have hssm : ContMDiff (𝓡 4) IF ∞
      (fun r => (⟨r, s r⟩ : VTotal E)) := hs
  have hTI : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ROp)) ∞
      (fun r => (⟨r, physicalEndInclusion G E r (T r)⟩ :
        TotalSpace ROp (fun r : Complement G => E.Fiber r →L[ℝ] E.Fiber r))) :=
    (actualEndGeometry G E).inclusion_smooth.comp hTsm
  have hprod : ContMDiff (𝓡 4) IF ∞
      (fun r => (⟨r, physicalEndInclusion G E r (T r) (s r)⟩ : VTotal E)) :=
    hTI.clm_bundle_apply hssm
  have hTq := (hTsm.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hsq := (hssm.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hpq := (hprod.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  change physicalEndInclusion G E q (actualSeedEndConnection G E T q v) (s q) =
    actualSeedConnection G E (fun r => physicalEndInclusion G E r (T r) (s r)) q v -
      physicalEndInclusion G E q (T q) (actualSeedConnection G E s q v)
  rw [seedEndConnection_apply_sum G E T q v,
    actualSeedConnection_apply_sum G E (fun r => physicalEndInclusion G E r (T r) (s r)) q hpq v,
    actualSeedConnection_apply_sum G E s q hsq v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hqa : q ∈ actualSeedDomain G E a :=
    actualSeedPartition_subordinate G E a
      (subset_closure (((actualSeedPartition G E).mem_finsupport q).mp ha))
  rw [seedEndLocalDerivative_commutator G E a T s q hqa hTq hsq v, smul_sub]

private theorem seedAdjointCoordinate_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : AdjF E q) (v : E.Fiber q) :
    (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (actualSeedAdjointCoordinatesL G E a q T) (actualSeedCoordinateMap G E a q v) =
      actualSeedCoordinateMap G E a q (physicalAdjointInclusion G E q T v) := by
  rw [actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ (physicalAdjointInclusion G E q T v)]
  simp only [actualSeedAdjointCoordinatesL, dif_pos hq]
  change (actualSeedCoordinates G E a ⟨q, hq⟩)
      (physicalAdjointInclusion G E q T ((actualSeedCoordinates G E a ⟨q, hq⟩).symm
        ((actualSeedCoordinates G E a ⟨q, hq⟩) v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem seedAdjointFrame_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : Adj) (v : E.Fiber q) :
    physicalAdjointInclusion G E q (actualSeedAdjointFrameL G E a q T) v =
      actualSeedFrameMap G E a q ((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) T (actualSeedCoordinateMap G E a q v)) := by
  rw [actualSeedCoordinates_on_domain G E a ⟨q, hq⟩ v,
    actualSeedFrameMap_on_domain G E a ⟨q, hq⟩]
  simp only [actualSeedAdjointFrameL, dif_pos hq]
  rfl

private theorem seedAdjointFrame_coordinate_action (a : Ambient d) (q : Complement G)
    (hq : q ∈ actualSeedDomain G E a) (T : AdjF E q) (w : SU2Model) :
    actualSeedFrameMap G E a q ((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (actualSeedAdjointCoordinatesL G E a q T) w) =
      physicalAdjointInclusion G E q T (actualSeedFrameMap G E a q w) := by
  rw [actualSeedFrameMap_on_domain G E a ⟨q, hq⟩,
    actualSeedFrameMap_on_domain G E a ⟨q, hq⟩ w]
  simp only [actualSeedAdjointCoordinatesL, dif_pos hq]
  change (actualSeedCoordinates G E a ⟨q, hq⟩).symm
      ((actualSeedCoordinates G E a ⟨q, hq⟩)
        (physicalAdjointInclusion G E q T ((actualSeedCoordinates G E a ⟨q, hq⟩).symm w))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Pointwise local commutator, for every section differentiable at the point. -/
private theorem seedAdjointLocalDerivative_commutator
    (a : Ambient d) (T : (q : Complement G) → AdjF E q)
    (s : ASDConfiguration.Section E) (q : Complement G) (hq : q ∈ actualSeedDomain G E a) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj))
      (fun r => (⟨r, T r⟩ : AdjTotal E)) q →
    MDifferentiableAt (𝓡 4) IF (fun r => (⟨r, s r⟩ : VTotal E)) q →
    ∀ v : TangentSpace (𝓡 4) q,
      physicalAdjointInclusion G E q (actualSeedAdjointLocalDerivative G E a T q v) (s q) =
        actualSeedLocalDerivative G E a (fun r => physicalAdjointInclusion G E r (T r) (s r)) q v -
          physicalAdjointInclusion G E q (T q) (actualSeedLocalDerivative G E a s q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro hT hs v
  have hTc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Adj)
      (fun r => actualSeedAdjointCoordinatesL G E a r (T r)) q :=
    flatCoefficients_mdifferentiableAt (actualSeedDomain G E a)
      (actualSeedAdjointCoordinatesL G E a) (seedAdjointCoordinatesTotal_contMDiffOn G E a) T hq hT
  have hsc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (actualSeedCoefficients G E a s) q :=
    flatCoefficients_mdifferentiableAt (actualSeedDomain G E a)
      (fun r => (actualSeedCoordinateMap G E a r).restrictScalars ℝ)
      (actualSeedCoordinatesTotal_contMDiffOn G E a) s hq hs
  have he : (fun r => actualSeedCoordinateMap G E a r (physicalAdjointInclusion G E r (T r) (s r))) =ᶠ[𝓝 q]
      (fun r => (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (actualSeedAdjointCoordinatesL G E a r (T r))
        (actualSeedCoefficients G E a s r)) := by
    filter_upwards [(actualSeedDomain G E a).isOpen.mem_nhds hq] with r hr
    exact (seedAdjointCoordinate_action G E a r hr (T r) (s r)).symm
  have hb := NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_bilinear
    (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) (fun r => actualSeedAdjointCoordinatesL G E a r (T r))
    (actualSeedCoefficients G E a s) q hTc hsc v
  have hd := (congrArg (fun L => L v)
    (NativeActualUnitaryConnectionCompatibility.actual_mvfderiv_congr he)).trans hb
  have hplus :
      actualSeedLocalDerivative G E a (fun r => physicalAdjointInclusion G E r (T r) (s r)) q v =
        physicalAdjointInclusion G E q (T q) (actualSeedLocalDerivative G E a s q v) +
          physicalAdjointInclusion G E q (actualSeedAdjointLocalDerivative G E a T q v) (s q) := by
    change actualSeedFrameMap G E a q
        (mvfderiv (𝓡 4) (fun r => actualSeedCoordinateMap G E a r
          (physicalAdjointInclusion G E r (T r) (s r))) q v) =
      physicalAdjointInclusion G E q (T q)
        (actualSeedFrameMap G E a q (mvfderiv (𝓡 4) (actualSeedCoefficients G E a s) q v)) +
      physicalAdjointInclusion G E q
        (actualSeedAdjointFrameL G E a q
          (mvfderiv (𝓡 4) (fun r => actualSeedAdjointCoordinatesL G E a r (T r)) q v)) (s q)
    rw [hd, map_add, seedAdjointFrame_coordinate_action G E a q hq]
    apply congrArg (fun w : E.Fiber q =>
      physicalAdjointInclusion G E q (T q)
        (actualSeedFrameMap G E a q (mvfderiv (𝓡 4) (actualSeedCoefficients G E a s) q v)) + w)
    exact (seedAdjointFrame_action G E a q hq
      (mvfderiv (𝓡 4) (fun r => actualSeedAdjointCoordinatesL G E a r (T r)) q v) (s q)).symm
  apply (eq_sub_iff_add_eq).mpr
  rw [add_comm]
  exact hplus.symm

/-- Actual native induced Adjoint connection for the SAME restricted seed A0. -/
def actualSeedNativeAdjointConnection :
    ASDAdjoint.NativeAdjointConnection E (actualAdjointGeometry G E) (actualSeedConnection G E) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  refine ⟨actualSeedAdjointConnection G E, seedAdjointConnection_smooth G E, ?_⟩
  intro T s hT hs q v
  have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun r => (⟨r, T r⟩ : AdjTotal E)) := hT
  have hssm : ContMDiff (𝓡 4) IF ∞
      (fun r => (⟨r, s r⟩ : VTotal E)) := hs
  have hTI : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ROp)) ∞
      (fun r => (⟨r, physicalAdjointInclusion G E r (T r)⟩ :
        TotalSpace ROp (fun r : Complement G => E.Fiber r →L[ℝ] E.Fiber r))) :=
    (actualAdjointGeometry G E).inclusion_smooth.comp hTsm
  have hprod : ContMDiff (𝓡 4) IF ∞
      (fun r => (⟨r, physicalAdjointInclusion G E r (T r) (s r)⟩ : VTotal E)) :=
    hTI.clm_bundle_apply hssm
  have hTq := (hTsm.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hsq := (hssm.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hpq := (hprod.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  change physicalAdjointInclusion G E q (actualSeedAdjointConnection G E T q v) (s q) =
    actualSeedConnection G E (fun r => physicalAdjointInclusion G E r (T r) (s r)) q v -
      physicalAdjointInclusion G E q (T q) (actualSeedConnection G E s q v)
  rw [seedAdjointConnection_apply_sum G E T q v,
    actualSeedConnection_apply_sum G E (fun r => physicalAdjointInclusion G E r (T r) (s r)) q hpq v,
    actualSeedConnection_apply_sum G E s q hsq v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hqa : q ∈ actualSeedDomain G E a :=
    actualSeedPartition_subordinate G E a
      (subset_closure (((actualSeedPartition G E).mem_finsupport q).mp ha))
  rw [seedAdjointLocalDerivative_commutator G E a T s q hqa hTq hsq v, smul_sub]

end KnotHolonomy.ContractRevision20261027.NativeActualSeedInducedConnections
end
end SeedNativeExactBody04

