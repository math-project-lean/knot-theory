import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalHomotopyInvariant

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function Manifold Topology CategoryTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open SourceCapFilledSmoothManifold
open SC07

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev OriginalInterior := ↥(capInteriorOpen x d n hn)

/-- The original inclusion, with the unchanged filled-cap topology. -/
def originalInteriorInclusion : C(OriginalInterior x d n hn, CapFilledCarrier x d n) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual SC07 collar push proves the singular homotopy equivalence.
No cohomology comparison is assumed and no differential-form carrier is
identified with rational singular cohomology. -/
def originalInteriorEquiv :
    ContinuousMap.HomotopyEquiv (OriginalInterior x d n hn) (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  let G := (sc07Data x d n hn).pushGeometry
  let i := originalInteriorInclusion x d n hn
  let r : C(CapFilledCarrier x d n, OriginalInterior x d n hn) :=
    ⟨endpointR x d n hn G, (endpointR_smooth x d n hn G).continuous⟩
  let KM : C(↥(Icc (0 : ℝ) 1) × OriginalInterior x d n hn,
      OriginalInterior x d n hn) :=
    ⟨fun z => interiorPush x d n hn G (z.1.val, z.2),
      (interiorPush_smooth x d n hn G).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let KF : C(↥(Icc (0 : ℝ) 1) × CapFilledCarrier x d n, CapFilledCarrier x d n) :=
    ⟨fun z => G.push (z.1.val, z.2),
      G.smooth.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hM : (ContinuousMap.id (OriginalInterior x d n hn)).Homotopy (r.comp i) :=
    ⟨KM, fun p => interiorPush_start x d n hn G p,
      fun p => interiorPush_end x d n hn G p⟩
  have hF : (ContinuousMap.id (CapFilledCarrier x d n)).Homotopy (i.comp r) :=
    ⟨KF, fun p => G.start p 0 le_rfl, fun _ => rfl⟩
  exact ⟨i, r, ContinuousMap.Homotopic.symm ⟨hM⟩,
    ContinuousMap.Homotopic.symm ⟨hF⟩⟩

theorem originalInteriorEquiv_forward :
    (originalInteriorEquiv x d n hn).toFun = originalInteriorInclusion x d n hn := rfl

def originalInteriorHomologyMap (k : ℕ) :=
  SSet.homologyMap
    (TopCat.toSSet.map (TopCat.ofHom (originalInteriorInclusion x d n hn))) DG01.coeff k

theorem originalInteriorHomologyMap_isIso (k : ℕ) :
    IsIso (originalInteriorHomologyMap x d n hn k) :=
  DG01.absoluteSupportEquiv (originalInteriorEquiv x d n hn) k

/-- The actual homology inclusion is invertible in every degree, in
particular the h required in the PD11 degree-two collar square. -/
def originalInteriorHomologyIso (k : ℕ) := by
  letI := originalInteriorHomologyMap_isIso x d n hn k
  exact asIso (originalInteriorHomologyMap x d n hn k)

theorem originalInteriorHomology_left (k : ℕ) :
    (originalInteriorHomologyIso x d n hn k).hom ≫
      (originalInteriorHomologyIso x d n hn k).inv = 𝟙 _ :=
  (originalInteriorHomologyIso x d n hn k).hom_inv_id

theorem originalInteriorHomology_right (k : ℕ) :
    (originalInteriorHomologyIso x d n hn k).inv ≫
      (originalInteriorHomologyIso x d n hn k).hom = 𝟙 _ :=
  (originalInteriorHomologyIso x d n hn k).inv_hom_id

#print axioms originalInteriorEquiv
#print axioms originalInteriorHomologyIso

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
