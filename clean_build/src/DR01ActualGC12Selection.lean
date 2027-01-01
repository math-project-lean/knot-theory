import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC12
import DR01GC12SelectionCore

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "DF" => range (inclusion B true)
local notation "DI" => range (actualInteriorInclusion x d n hn)

/-- Direct constructor from the ORIGINAL GC12 sameWitness certificate.
Each existential is selected with its complete original predicate. The
selected cover is stored directly, and every local homotopy field is exactly
`copyConjugateHomotopy E b H` for the H selected from that certificate.
There is no choice from Nonempty ActualGC12Selection or from a weakened
Nonempty ActualLocalContraction assertion. -/
def actualGC12Selection
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (GC : GC12Data x d n hn gphysical) : ActualGC12Selection x d n hn := by
  let W := actualGC01Data x d n hn
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := W.atlas
  let : IsManifold DoubleModel ∞ DM := (actualDoubleAtlasClasses W).1
  let : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
  let : T2Space DM := (actualDoubleAtlasClasses W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  have h := GC.sameWitness
  dsimp only at h
  obtain ⟨C, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨γ, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hdim, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨C', h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨hB, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hγzero, hrad, htarget, hread, hinv, hpull, hphys, h⟩
  obtain ⟨L₄, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨L, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hL, h⟩
  obtain ⟨S, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨a, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hballs, hcover, hgeo, hclip, hface, hQ, h⟩
  obtain ⟨P, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hPsupp, hPsum, hprzero, hlocal⟩
  let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
  let hS : ∀ p, IsOpen (S p) := fun p => (hballs p).2.1
  refine { S := S, labels := a, open_sets := hS, cover := hcover, localGeometry := ?_ }
  intro J hJ hJa hboundary hnonempty
  have h := hlocal J hJ hJa hboundary hnonempty
  obtain ⟨x₀, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨p₀, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hp₀, h⟩
  obtain ⟨b, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hbvalue, h⟩
  obtain ⟨hb, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨D₀, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨B₀, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨r, h⟩ := Classical.indefiniteDescription _ h
  obtain ⟨w, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hr, hw, hnormal, hfit, hballread, h⟩
  obtain ⟨H, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hArc, hgeopath, hheight, h⟩
  obtain ⟨hpres, h⟩ := Classical.indefiniteDescription _ h
  rcases h with ⟨hfix, hrest⟩
  let V := actualIntersectionOpen x d n hn S a hS J hJa
  let Wset : Set DM := (⋂ p ∈ J, S p) ∩ DF
  let E := actualIntersectionHomeomorph x d n hn S a hS J hJa
  let e := ordinaryManifoldChart L₄ p₀.val
  have hE : ∀ y : V, (E y).val = inclusion B true y.val := fun _ => rfl
  have hball : Wset ⊆ e.chart.symm ''
      pathBall (nativeChartMatrix DoubleModel D.metric e.chart) e.chart.target
        (e.chart p₀.val) r := by
    rw [← hballread]
    intro y hy
    exact mem_iInter₂.mp hy.1 p₀ hp₀
  refine {
    point := E.symm b
    point_boundary := copyConjugateHomotopy_base_boundary x d n hn V Wset E hE b hb
    homotopy := copyConjugateHomotopy E b H
    preserves_boundary := copyConjugateHomotopy_preserves_actual_boundary
      x d n hn V Wset E hE b H hpres
    fixes_point := ?_
    ambient := actualFilledNormalArc x d n hn W D.metric e B₀ b.val V
    ambient_agrees := actualFilledNormalArc_agrees x d n hn W D.metric e B₀
      V Wset E hE b H hArc
    ambient_smooth := actualFilledNormalArc_contMDiffOn x d n hn W D.metric e
      D.metric_smooth D.metric_symm D.metric_pos B₀ hnormal hfit V Wset E hE b hball H hArc
  }
  intro t
  change E.symm (H (t, E (E.symm b))) = E.symm b
  rw [E.apply_symm_apply, hfix]


/-- Exact readback of the original H after the literal carrier transport
used in the local homotopy field of actualGC12Selection. -/
theorem gc12SelectedHomotopy_copy_readback
    {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    (E : A ≃ₜ Z) (b : Z)
    (H : (ContinuousMap.id Z).Homotopy (ContinuousMap.const Z b))
    (q : unitInterval × A) :
    E (copyConjugateHomotopy E b H q) = H (q.1, E q.2) :=
  E.apply_symm_apply _

/-- The ambient family integrated in the actual construction agrees on
all of the closed time interval with its directly selected homotopy. -/
theorem actualGC12Selection_ambient_readback
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (GC : GC12Data x d n hn gphysical) :
    let G := actualGC12Selection x d n hn gphysical GC
    ∀ (J : Set DF) (hJ : J.Nonempty) (hJa : J ⊆ (↑G.labels : Set DF))
      (hboundary : ∀ p ∈ J, p.val ∉ DI)
      (hnonempty : ((⋂ p ∈ J, G.S p) ∩ DF).Nonempty)
      (q : unitInterval × actualIntersectionOpen x d n hn G.S G.labels G.open_sets J hJa),
      (G.localGeometry J hJ hJa hboundary hnonempty).ambient (q.1.val, q.2) =
        ((G.localGeometry J hJ hJa hboundary hnonempty).homotopy q).val := by
  dsimp only
  intro J hJ hJa hboundary hnonempty q
  exact ((actualGC12Selection x d n hn gphysical GC).localGeometry
    J hJ hJa hboundary hnonempty).ambient_agrees q

#print axioms actualGC12Selection
#print axioms gc12SelectedHomotopy_copy_readback
#print axioms actualGC12Selection_ambient_readback


end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
