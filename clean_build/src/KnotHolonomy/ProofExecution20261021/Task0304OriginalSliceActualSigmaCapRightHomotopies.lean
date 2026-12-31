import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaOverlapPath
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

/-!
Actual cap right homotopies on the SAME overlap packet. The sole producer import
is planned until its original contract is canonically available. New geometry
uses closed two-piece pasting and the actual embedding inverse on its range.
No H1 assumption or full homotopy-equivalence conclusion is introduced.
-/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaCapRightHomotopies
open Set Function _root_.Topology Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
open Task0304OriginalSurfacePositiveRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint
open Task0304OriginalSliceGloballyCapturedUnionBothSeams
open Task0304OriginalSliceActualCompactSigmaPhysicalCover
open Task0304OriginalSliceActualSigmaOverlapPath
set_option autoImplicit false

private theorem closedPaste_two
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s t : Set X) (hs : IsClosed s) (ht : IsClosed t)
    (hc : s ∪ t = Set.univ)
    (f : C(↥s, Y)) (g : C(↥t, Y))
    (hfg : ∀ x (hx : x ∈ s) (hy : x ∈ t),
      f ⟨x, hx⟩ = g ⟨x, hy⟩) :
    ∃ F : C(X, Y),
      (∀ x : ↥s, F x = f x) ∧
      (∀ x : ↥t, F x = g x) := by
  classical
  have hxt (x : X) (hx : x ∉ s) : x ∈ t := by
    have hm : x ∈ s ∪ t := by rw [hc]; trivial
    exact hm.resolve_left hx
  let k : X → Y := fun x =>
    if hx : x ∈ s then f ⟨x, hx⟩ else g ⟨x, hxt x hx⟩
  have hks (x : ↥s) : k x = f x := by
    simp only [k, dif_pos x.property]
  have hkt (x : ↥t) : k x = g x := by
    by_cases hx : x.val ∈ s
    · simpa only [k, dif_pos hx] using hfg x hx x.property
    · simp only [k, dif_neg hx]
  have hcs : ContinuousOn k s := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : s.domRestrict k = (f : ↥s → Y) := funext hks
    exact he.symm ▸ f.continuous
  have hct : ContinuousOn k t := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : t.domRestrict k = (g : ↥t → Y) := funext hkt
    exact he.symm ▸ g.continuous
  have hk : Continuous k := continuousOn_univ.mp (by
    simpa only [hc] using hcs.union_of_isClosed hct hs ht)
  exact ⟨⟨k, hk⟩, hks, hkt⟩

theorem original_slice_actual_sigma_cap_right_homotopies
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) : by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
        (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
        (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : E4)
          let CS : Circle → ℝ → E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → E4 := fun z =>
            OrientedSphereChart.ambientMap (finalBoundary m hm z)
          let N : Circle → E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
          let AF : Circle → E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                _root_.Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ _root_.Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
                  ∃ V : Set (Circle × (ℝ × (IF × IS))),
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Aδ ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - δ < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - δ < fS x}
                      ∃ Vg : Set (Circle × (ℝ × (IF × IS))),
                        IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, E4) J p)) ∧
                        ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ < epsF ∧ τ < epsS ∧
                          ∃ c : ℝ → ℝ × ℝ,
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < τ ∧
                              0 ≤ (c r).2 ∧ (c r).2 < τ) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                            ∃ (cF : ℝ → IF) (cS : ℝ → IS),
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H ∧
                                Function.Injective H ∧
                                (∀ p : Circle × ℝ,
                                  Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓘(ℝ)))
                                      𝓘(ℝ, E4) H p)) ∧
                                letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                                let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
                                let F : A → E4 := fun p => H (p.1, p.2.val)
                                let minusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨-1, le_rfl, by norm_num⟩
                                let plusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨1, by norm_num, le_rfl⟩
                                IsCompact (Set.univ : Set A) ∧
                                  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
                                  _root_.Topology.IsEmbedding F ∧
                                  (∀ p : A, Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) ∧
                                  (∀ z : Circle,
                                    F (z, minusEndpoint) = CS z (cS (-1)).val) ∧
                                  (∀ z : Circle,
                                    F (z, plusEndpoint) = CF z (cF 1).val) ∧
                                  0 < (cS (-1)).val ∧ 0 < (cF 1).val ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : w.surface.core.carrier),
                                    F (z, r) = v.embedding p ↔
                                      r.val = -1 ∧
                                      p = curve fS bcS (qS z, (cS (-1)).val)) ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : SF.core.carrier),
                                    F (z, r) = (FF.embedding p : E4) ↔
                                      r.val = 1 ∧
                                      p = curve fF bcF (qF z, (cF 1).val)) ∧
                                  (let aS := (cS (-1)).val
                                   let aF := (cF 1).val
                                   let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                                   let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                                   let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
                                   let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
                                   let K : Set E4 := (iF '' RF ∪ Set.range F) ∪ iS '' RS
                                   (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < aS ∧ eta0 < epsS - aS ∧
                                     let T0 : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta0) eta0, isOpen_Ioo⟩
                                     let U0 : TopologicalSpace.Opens w.surface.core.carrier :=
                                       ⟨{p | |(1 - fS p) - aS| < eta0},
                                         isOpen_lt (((continuous_const.sub fS.contMDiff.continuous).sub continuous_const).abs) continuous_const⟩
                                     ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel (Circle × ↥T0) ↥U0 ∞,
                                       (∀ p : Circle × ↥T0, (D p).val = curve fS bcS (qS p.1, aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val = 1 - (aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val ≤ 1 - aS ↔ 0 ≤ p.2.val) ∧
                                       ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
                                         ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧
                                           (V : Set ℝ) ⊆ Set.Ioo (-2 : ℝ) 0 ∧
                                           let T : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
                                           ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                                             (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = -1 ∧
                                             (∀ s : ↥T, (cS (rho s)).val = aS + s.val) ∧
                                             (∀ s : ↥T, (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧
                                               (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
                                             let lift : ↥T → ↥T0 := fun s => ⟨s.val, by
                                               obtain ⟨hslo, hshi⟩ := s.property
                                               constructor <;> linarith⟩
                                             let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
                                             ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
                                               Function.Injective G ∧
                                               (∀ p : Circle × ↥T, Function.Injective
                                                 (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p)) ∧
                                               (∀ p : Circle × ↥T, 0 ≤ p.2.val →
                                                 G p = iS (D (p.1, lift p.2)).val) ∧
                                               (∀ p : Circle × ↥T, p.2.val ≤ 0 →
                                                 ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rho p.2 : ℝ) ∧ G p = F (p.1, r)) ∧
                                               ∃ hmem : ∀ p : Circle × ↥T, G p ∈ K,
                                                 _root_.Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val)) ∧
                                   (∃ eta0F : ℝ, 0 < eta0F ∧ eta0F < aF ∧ eta0F < epsF - aF ∧
                                      let T0F : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0F) eta0F, isOpen_Ioo⟩
                                      let U0F : TopologicalSpace.Opens SF.core.carrier :=
                                        ⟨{p | |(1 - fF p) - aF| < eta0F},
                                          isOpen_lt (((continuous_const.sub fF.contMDiff.continuous).sub
                                            continuous_const).abs) continuous_const⟩
                                      ∃ DF : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
                                          (Circle × ↥T0F) ↥U0F ∞,
                                        (∀ p : Circle × ↥T0F,
                                          (DF p).val = curve fF bcF (qF p.1, aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val = 1 - (aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val ≤ 1 - aF ↔ 0 ≤ p.2.val) ∧
                                        ∃ (etaF : ℝ) (hetaF : 0 < etaF) (hetaeta0F : etaF < eta0F),
                                          ∃ VF : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ VF ∧
                                            (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
                                            let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF, isOpen_Ioo⟩
                                            ∃ rhoF : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞,
                                              (rhoF ⟨0, by constructor <;> linarith⟩ : ℝ) = 1 ∧
                                              (∀ s : ↥TF, (cF (rhoF s)).val = aF + s.val) ∧
                                              (∀ s : ↥TF,
                                                (s.val ≤ 0 ↔ (rhoF s : ℝ) ≤ 1) ∧
                                                (0 ≤ s.val ↔ (1 : ℝ) ≤ (rhoF s : ℝ))) ∧
                                              let liftF : ↥TF → ↥T0F := fun s =>
                                                ⟨s.val, by
                                                  obtain ⟨hslo, hshi⟩ := s.property
                                                  constructor <;> linarith⟩
                                              let GF : Circle × ↥TF → E4 := fun p => H (p.1, (rhoF p.2 : ℝ))
                                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ GF ∧
                                                Function.Injective GF ∧
                                                (∀ p : Circle × ↥TF, Function.Injective
                                                  (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) GF p)) ∧
                                                (∀ p : Circle × ↥TF, 0 ≤ p.2.val →
                                                  GF p = iF (DF (p.1, liftF p.2)).val) ∧
                                                (∀ p : Circle × ↥TF, p.2.val ≤ 0 →
                                                  ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rhoF p.2 : ℝ) ∧
                                                    GF p = F (p.1, r)) ∧
                                                ∃ hmemF : ∀ p : Circle × ↥TF, GF p ∈ K,
                                                  _root_.Topology.IsOpenEmbedding
                                                    (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) ∧
                                                  (∀ p : ↥RS, iS p.val ∉ Set.range GF) ∧
                                                  (∀ p : A, F p ∈ Set.range GF ↔ p.2.val ∈ (VF : Set ℝ)) ∧
                                                  (∀ p : ↥RF, iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val)) ∧
                                    let Kminus : Set E4 :=
                                      iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)}
                                    let Kplus : Set E4 :=
                                      iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val}
                                    let Sigma : Type u := ULift.{u} ↥K
                                    let iSigma : Sigma → E4 := fun p => p.down.val
                                    let jF : ULift.{u} ↥RF → Sigma := fun p =>
                                      ULift.up (⟨iF p.down.val,
                                        Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥K)
                                    let jS : ↥RS → Sigma := fun p =>
                                      ULift.up (⟨iS p.val,
                                        Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥K)
                                    let jA : ULift.{u} A → Sigma := fun p =>
                                      ULift.up (⟨F p.down,
                                        Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥K)
                                    let Uphys : Set Sigma := {p | iSigma p ∉ Kminus}
                                    let Vphys : Set Sigma := {p | iSigma p ∉ Kplus}
                                    IsCompact K ∧
                                      IsCompact Kminus ∧ IsCompact Kplus ∧
                                      Disjoint Kminus Kplus ∧
                                      CompactSpace Sigma ∧
                                      _root_.Topology.IsEmbedding iSigma ∧
                                      _root_.Topology.IsEmbedding jF ∧
                                      _root_.Topology.IsEmbedding jS ∧
                                      _root_.Topology.IsEmbedding jA ∧
                                      (∀ p : ULift.{u} ↥RF, iSigma (jF p) = iF p.down.val) ∧
                                      (∀ p : ↥RS, iSigma (jS p) = iS p.val) ∧
                                      (∀ p : ULift.{u} A, iSigma (jA p) = F p.down) ∧
                                      IsOpen Uphys ∧ IsOpen Vphys ∧
                                      (∀ p : ULift.{u} ↥RF, jF p ∈ Uphys) ∧
                                      (∀ p : ↥RS, jS p ∈ Vphys) ∧
                                      Uphys ∪ Vphys = Set.univ ∧
                                    let AMid : Set (ULift.{u} A) :=
                                      {p | -(1 / 2 : ℝ) < p.down.2.val ∧
                                        p.down.2.val < (1 / 2 : ℝ)}
                                    let Mid0 : Type :=
                                      Circle × ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
                                    let Mid : Type u := ULift.{u} Mid0
                                    let toA : Mid → ULift.{u} A := fun p =>
                                      ULift.up (p.down.1,
                                        ⟨p.down.2.val,
                                          ⟨le_trans (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ))
                                              p.down.2.property.1.le,
                                            le_trans p.down.2.property.2.le
                                              (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩⟩)
                                    let iMid : Mid → Sigma := jA ∘ toA
                                    Uphys ∩ Vphys = jA '' AMid ∧
                                      (∀ p : Mid,
                                        iSigma (iMid p) = H (p.down.1, p.down.2.val)) ∧
                                      ∃ hMid : ∀ p : Mid, iMid p ∈ Uphys ∩ Vphys,
                                        let midSurj : Mid → ↥(Uphys ∩ Vphys) :=
                                          fun p => ⟨iMid p, hMid p⟩
                                        Continuous midSurj ∧
                                          Function.Surjective midSurj ∧
                                          (∃ x0 : ↥(Uphys ∩ Vphys),
                                            ∀ x : ↥(Uphys ∩ Vphys),
                                              Nonempty (Path x0 x)) ∧
                                          ∃ (incF : C(ULift.{u} ↥RF, ↥Uphys))
                                            (retF : C(↥Uphys, ULift.{u} ↥RF)),
                                            (∀ p : ULift.{u} ↥RF, (incF p).val = jF p) ∧
                                            (incF.comp retF).Homotopic
                                              (ContinuousMap.id ↥Uphys) ∧
                                            ∃ (incS : C(↥RS, ↥Vphys))
                                              (retS : C(↥Vphys, ↥RS)),
                                              (∀ p : ↥RS, (incS p).val = jS p) ∧
                                              (incS.comp retS).Homotopic
                                                (ContinuousMap.id ↥Vphys)
                                   )
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, he, B, hB, hBsmooth, h0⟩ :=
    original_slice_actual_compact_sigma_physical_overlap m hm h2 w
  refine ⟨Kprime, v, e, he, B, hB, hBsmooth, ?_⟩
  intro epsF epsS IF IS zeroF zeroS qF qS CF CS q N AF AS J
  rcases h0 with ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, h1⟩
  refine ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, ?_⟩
  intro Tdelta
  rcases h1 with ⟨hTcompact, hTU, hTembedding, h2rest⟩
  refine ⟨hTcompact, hTU, hTembedding, ?_⟩
  intro Adelta
  rcases h2rest with ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, h3⟩
  refine ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, ?_⟩
  intro WF WS
  rcases h3 with ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, h4⟩
  refine ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, ?_⟩
  intro H
  rcases h4 with ⟨hHsmooth, hHinjective, hHimmersion, h5⟩
  refine ⟨hHsmooth, hHinjective, hHimmersion, ?_⟩
  intro A F minusEndpoint plusEndpoint
  rcases h5 with ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, h6⟩
  refine ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, ?_⟩
  intro aS aF RF RS iF iS K
  rcases h6 with ⟨hNegative, hPositive, h7⟩
  refine ⟨hNegative, hPositive, ?_⟩
  intro Kminus Kplus Sigma iSigma jF jS jA Uphys Vphys
  rcases h7 with ⟨hKcompact, hKminusCompact, hKplusCompact, hKDisjoint,
    hSigmaCompact, hiSigma, hjF, hjS, hJA, hJFvalue, hJSvalue, hJAEq,
    hUphys, hVphys, hjFU, hjSV, hCover, h8⟩
  refine ⟨hKcompact, hKminusCompact, hKplusCompact, hKDisjoint,
    hSigmaCompact, hiSigma, hjF, hjS, hJA, hJFvalue, hJSvalue, hJAEq,
    hUphys, hVphys, hjFU, hjSV, hCover, ?_⟩
  intro AMid Mid0 Mid toA iMid
  rcases h8 with ⟨hIntersection, hMidValue, hMid, h9⟩
  refine ⟨hIntersection, hMidValue, hMid, ?_⟩
  intro midSurj
  rcases h9 with ⟨hMidContinuous, hMidSurjective, hPaths⟩
  refine ⟨hMidContinuous, hMidSurjective, hPaths, ?_⟩

  have hEndF (z : Circle) :
      ∃ p : ULift.{u} ↥RF, iF p.down.val = F (z, plusEndpoint) := by
    rcases hPositive with ⟨eta0F, hEta0F, hEta0Fa, hEta0Feps,
      DF, hDFcurve, hDFclock, hDFrest⟩
    let t0 : ↥(Ioo (-eta0F) eta0F) :=
      ⟨0, by constructor <;> linarith⟩
    let p : SF.core.carrier := (DF (z, t0)).val
    have hLevel : fF p = 1 - aF := by
      have hh := hDFclock (z, t0)
      change fF p = 1 - (aF + 0) at hh
      exact hh.trans (congrArg (fun r : ℝ => 1 - r) (add_zero aF))
    have hp : p ∈ RF := hLevel.le
    have hCurve : p = curve fF bcF (qF z, aF) := by
      have hh := hDFcurve (z, t0)
      change p = curve fF bcF (qF z, aF + 0) at hh
      exact hh.trans (congrArg (fun r : ℝ => curve fF bcF (qF z, r)) (add_zero aF))
    refine ⟨ULift.up ⟨p, hp⟩, ?_⟩
    exact ((hFaceF z plusEndpoint p).mpr ⟨rfl, hCurve⟩).symm
  have hEndS (z : Circle) :
      ∃ p : ↥RS, iS p.val = F (z, minusEndpoint) := by
    rcases hNegative with ⟨eta0, hEta0, hEta0a, hEta0eps,
      D, hDcurve, hDclock, hDrest⟩
    let t0 : ↥(Ioo (-eta0) eta0) :=
      ⟨0, by constructor <;> linarith⟩
    let p : w.surface.core.carrier := (D (z, t0)).val
    have hLevel : fS p = 1 - aS := by
      have hh := hDclock (z, t0)
      change fS p = 1 - (aS + 0) at hh
      exact hh.trans (congrArg (fun r : ℝ => 1 - r) (add_zero aS))
    have hp : p ∈ RS := hLevel.le
    have hCurve : p = curve fS bcS (qS z, aS) := by
      have hh := hDcurve (z, t0)
      change p = curve fS bcS (qS z, aS + 0) at hh
      exact hh.trans (congrArg (fun r : ℝ => curve fS bcS (qS z, r)) (add_zero aS))
    refine ⟨⟨p, hp⟩, ?_⟩
    exact ((hFaceS z minusEndpoint p).mpr ⟨rfl, hCurve⟩).symm

  have hMinusMem (a : A) : F a ∈ Kminus ↔ a.2.val ≤ -(1 / 2 : ℝ) := by
    constructor
    · intro hx
      rcases hx with hs | ha
      · rcases hs with ⟨s, hs, hEq⟩
        have hr : a.2.val = -1 := ((hFaceS a.1 a.2 s).mp hEq.symm).1
        exact hr.le.trans (by norm_num)
      · rcases ha with ⟨b, hb, hEq⟩
        have hba : b = a := hFembedding.injective hEq
        exact hba ▸ hb
    · intro ha
      exact Or.inr ⟨a, ha, rfl⟩
  have hPlusMem (a : A) : F a ∈ Kplus ↔ (1 / 2 : ℝ) ≤ a.2.val := by
    constructor
    · intro hx
      rcases hx with hf | ha
      · rcases hf with ⟨f, hf, hEq⟩
        have hr : a.2.val = 1 := ((hFaceF a.1 a.2 f).mp hEq.symm).1
        exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr.ge
      · rcases ha with ⟨b, hb, hEq⟩
        have hba : b = a := hFembedding.injective hEq
        exact hba ▸ hb
    · intro ha
      exact Or.inr ⟨a, ha, rfl⟩
  have hAU (p : ULift.{u} A) :
      jA p ∈ Uphys ↔ -(1 / 2 : ℝ) < p.down.2.val := by
    change ¬ (iSigma (jA p) ∈ Kminus) ↔ _
    have he : (iSigma (jA p) ∈ Kminus) = (F p.down ∈ Kminus) :=
      congrArg (fun x : E4 => x ∈ Kminus) (hJAEq p)
    exact (not_congr ((Iff.of_eq he).trans (hMinusMem p.down))).trans not_le
  have hAV (p : ULift.{u} A) :
      jA p ∈ Vphys ↔ p.down.2.val < (1 / 2 : ℝ) := by
    change ¬ (iSigma (jA p) ∈ Kplus) ↔ _
    have he : (iSigma (jA p) ∈ Kplus) = (F p.down ∈ Kplus) :=
      congrArg (fun x : E4 => x ∈ Kplus) (hJAEq p)
    exact (not_congr ((Iff.of_eq he).trans (hPlusMem p.down))).trans not_le

  let XU : Type u := ↥Uphys
  let XV : Type u := ↥Vphys
  let CapF : Type u := ULift.{u} ↥RF
  let CapS : Type u := ↥RS
  let incF : C(CapF, XU) := ⟨fun p => ⟨jF p, hjFU p⟩,
    hjF.continuous.subtype_mk hjFU⟩
  let incS : C(CapS, XV) := ⟨fun p => ⟨jS p, hjSV p⟩,
    hjS.continuous.subtype_mk hjSV⟩
  have hincF : _root_.Topology.IsEmbedding incF := by
    have hv : _root_.Topology.IsEmbedding (Subtype.val : XU → Sigma) :=
      _root_.Topology.IsEmbedding.subtypeVal
    apply hv.of_comp_iff.mp
    exact hjF
  have hincS : _root_.Topology.IsEmbedding incS := by
    have hv : _root_.Topology.IsEmbedding (Subtype.val : XV → Sigma) :=
      _root_.Topology.IsEmbedding.subtypeVal
    apply hv.of_comp_iff.mp
    exact hjS
  let eU : C(XU, E4) := ⟨fun x => iSigma x.val,
    hiSigma.continuous.comp continuous_subtype_val⟩
  let eV : C(XV, E4) := ⟨fun x => iSigma x.val,
    hiSigma.continuous.comp continuous_subtype_val⟩
  have heU : Function.Injective eU := fun x y h => Subtype.ext (hiSigma.injective h)
  have heV : Function.Injective eV := fun x y h => Subtype.ext (hiSigma.injective h)
  let capF : Set XU := Set.range incF
  let capS : Set XV := Set.range incS
  let annF : Set XU := eU ⁻¹' Set.range F
  let annS : Set XV := eV ⁻¹' Set.range F
  letI : CompactSpace ↥RF := isCompact_iff_compactSpace.mp (sublevel_isCompact fF (1 - aF))
  letI : CompactSpace ↥RS := isCompact_iff_compactSpace.mp (sublevel_isCompact fS (1 - aS))
  have hcapF : IsClosed capF := (isCompact_range incF.continuous).isClosed
  have hcapS : IsClosed capS := (isCompact_range incS.continuous).isClosed
  have hRangeF : IsClosed (Set.range F) := by
    have hc : IsCompact (Set.range F) := by
      simpa only [Set.image_univ] using hAcompact.image hFembedding.continuous
    exact hc.isClosed
  have hannF : IsClosed annF := hRangeF.preimage eU.continuous
  have hannS : IsClosed annS := hRangeF.preimage eV.continuous
  have hcoverF : capF ∪ annF = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : eU x ∈ (iF '' RF ∪ Set.range F) ∪ iS '' RS := x.val.down.property
      rcases hx with (hf | ha) | hs
      · rcases hf with ⟨p, hp, hEq⟩
        left
        refine ⟨ULift.up ⟨p, hp⟩, ?_⟩
        apply heU
        exact (hJFvalue (ULift.up ⟨p, hp⟩)).trans hEq
      · exact Or.inr ha
      · exact False.elim (x.property (Or.inl hs))
  have hcoverS : capS ∪ annS = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : eV x ∈ (iF '' RF ∪ Set.range F) ∪ iS '' RS := x.val.down.property
      rcases hx with (hf | ha) | hs
      · exact False.elim (x.property (Or.inl hf))
      · exact Or.inr ha
      · rcases hs with ⟨p, hp, hEq⟩
        left
        refine ⟨⟨p, hp⟩, ?_⟩
        apply heV
        exact (hJSvalue ⟨p, hp⟩).trans hEq
  let invF : C(↥(Set.range F), A) :=
    ⟨hFembedding.toHomeomorph.symm, hFembedding.toHomeomorph.symm.continuous⟩
  let parF : C(↥annF, A) := invF.comp
    ⟨fun x => ⟨eU x.val, x.property⟩,
      (eU.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.property)⟩
  let parS : C(↥annS, A) := invF.comp
    ⟨fun x => ⟨eV x.val, x.property⟩,
      (eV.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.property)⟩
  have hparF (x : ↥annF) : F (parF x) = eU x.val := by
    exact congrArg (fun y : ↥(Set.range F) => y.val)
      (hFembedding.toHomeomorph.apply_symm_apply ⟨eU x.val, x.property⟩)
  have hparS (x : ↥annS) : F (parS x) = eV x.val := by
    exact congrArg (fun y : ↥(Set.range F) => y.val)
      (hFembedding.toHomeomorph.apply_symm_apply ⟨eV x.val, x.property⟩)
  have hparF_gt (x : ↥annF) : -(1 / 2 : ℝ) < (parF x).2.val := by
    have he : jA (ULift.up (parF x)) = x.val.val :=
      hiSigma.injective ((hJAEq (ULift.up (parF x))).trans (hparF x))
    have hx : jA (ULift.up (parF x)) ∈ Uphys :=
      Eq.mp (congrArg (fun z : Sigma => z ∈ Uphys) he.symm) x.val.property
    exact (hAU (ULift.up (parF x))).mp hx
  have hparS_lt (x : ↥annS) : (parS x).2.val < (1 / 2 : ℝ) := by
    have he : jA (ULift.up (parS x)) = x.val.val :=
      hiSigma.injective ((hJAEq (ULift.up (parS x))).trans (hparS x))
    have hx : jA (ULift.up (parS x)) ∈ Vphys :=
      Eq.mp (congrArg (fun z : Sigma => z ∈ Vphys) he.symm) x.val.property
    exact (hAV (ULift.up (parS x))).mp hx
  have hAnnCapF (x : ↥annF) (hx : x.val ∈ capF) : (parF x).2.val = 1 := by
    rcases hx with ⟨p, hp⟩
    have he : eU x.val = iF p.down.val :=
      (congrArg (fun y : XU => eU y) hp).symm.trans (hJFvalue p)
    exact ((hFaceF (parF x).1 (parF x).2 p.down.val).mp ((hparF x).trans he)).1
  have hAnnCapS (x : ↥annS) (hx : x.val ∈ capS) : (parS x).2.val = -1 := by
    rcases hx with ⟨p, hp⟩
    have he : eV x.val = iS p.val :=
      (congrArg (fun y : XV => eV y) hp).symm.trans (hJSvalue p)
    exact ((hFaceS (parS x).1 (parS x).2 p.val).mp ((hparS x).trans he)).1
  have hEndCapF (a : A) (x : XU) (hx : eU x = F a)
      (ha : a.2.val = 1) : x ∈ capF := by
    obtain ⟨p, hp⟩ := hEndF a.1
    have ha' : a = (a.1, plusEndpoint) := Prod.ext rfl (Subtype.ext ha)
    refine ⟨p, heU ?_⟩
    exact ((hJFvalue p).trans hp).trans ((congrArg F ha').symm.trans hx.symm)
  have hEndCapS (a : A) (x : XV) (hx : eV x = F a)
      (ha : a.2.val = -1) : x ∈ capS := by
    obtain ⟨p, hp⟩ := hEndS a.1
    have ha' : a = (a.1, minusEndpoint) := Prod.ext rfl (Subtype.ext ha)
    refine ⟨p, heV ?_⟩
    exact ((hJSvalue p).trans hp).trans ((congrArg F ha').symm.trans hx.symm)

  have hRightF :
      ∃ retF : C(XU, CapF),
        (incF.comp retF).Homotopic (ContinuousMap.id XU) := by
    classical
    have htimeF :
        Continuous (fun p : unitInterval × ↥annF => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hradiusF :
        Continuous (fun p : unitInterval × ↥annF =>
          ((parF p.2).2 : ℝ)) :=
      continuous_subtype_val.comp
        (continuous_snd.comp (parF.continuous.comp continuous_snd))
    let rhoF : C(unitInterval × ↥annF, ↥(Set.Icc (-1 : ℝ) 1)) :=
      { toFun := fun p =>
          ⟨(1 - (p.1 : ℝ)) * ((parF p.2).2 : ℝ) + (p.1 : ℝ), by
            have ht := p.1.property
            have hr := (parF p.2).2.property
            have hlo : 0 ≤
                (1 - (p.1 : ℝ)) * (((parF p.2).2 : ℝ) + 1) :=
              mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [hr.1])
            have hhi : 0 ≤
                (1 - (p.1 : ℝ)) * (1 - ((parF p.2).2 : ℝ)) :=
              mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr.2)
            constructor <;> nlinarith only [hlo, hhi, ht.1]⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact ((continuous_const.sub htimeF).mul hradiusF).add htimeF }
    let paramF : C(unitInterval × ↥annF, A) :=
      ⟨fun p => ((parF p.2).1, rhoF p),
        (continuous_fst.comp (parF.continuous.comp continuous_snd)).prodMk
          rhoF.continuous⟩
    let liftParamF : C(unitInterval × ↥annF, ULift.{u} A) :=
      ⟨fun p => ULift.up (paramF p),
        continuous_uliftUp.comp paramF.continuous⟩
    have hparam_gtF (p : unitInterval × ↥annF) :
        -(1 / 2 : ℝ) < (paramF p).2.val := by
      have ht := p.1.property
      have hr := (parF p.2).2.property
      have hbase := hparF_gt p.2
      have hmove : 0 ≤ (p.1 : ℝ) * (1 - ((parF p.2).2 : ℝ)) :=
        mul_nonneg ht.1 (sub_nonneg.mpr hr.2)
      change -(1 / 2 : ℝ) <
        (1 - (p.1 : ℝ)) * ((parF p.2).2 : ℝ) + (p.1 : ℝ)
      nlinarith
    have hparam_memF (p : unitInterval × ↥annF) :
        jA (liftParamF p) ∈ Uphys :=
      (hAU (liftParamF p)).mpr (hparam_gtF p)
    let annHomF : C(unitInterval × ↥annF, XU) :=
      ⟨fun p => ⟨jA (liftParamF p), hparam_memF p⟩,
        (hJA.continuous.comp liftParamF.continuous).subtype_mk hparam_memF⟩
    have hann_evalF (p : unitInterval × ↥annF) :
        eU (annHomF p) = F (paramF p) := by
      change iSigma (jA (liftParamF p)) = F (paramF p)
      exact hJAEq (liftParamF p)
    have hparam_zeroF (x : ↥annF) : paramF (0, x) = parF x := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (1 - (0 : ℝ)) * ((parF x).2 : ℝ) + (0 : ℝ) =
          ((parF x).2 : ℝ)
        norm_num
    have hann_zeroF (x : ↥annF) : annHomF (0, x) = x.val := by
      apply heU
      exact (hann_evalF (0, x)).trans
        ((congrArg F (hparam_zeroF x)).trans (hparF x))
    let sDomF : Set (unitInterval × XU) := Prod.snd ⁻¹' capF
    let tDomF : Set (unitInterval × XU) := Prod.snd ⁻¹' annF
    have hsDomF : IsClosed sDomF := hcapF.preimage continuous_snd
    have htDomF : IsClosed tDomF := hannF.preimage continuous_snd
    have hcoverDomF : sDomF ∪ tDomF = Set.univ := by
      change (Prod.snd ⁻¹' capF) ∪ (Prod.snd ⁻¹' annF) = Set.univ
      rw [← Set.preimage_union, hcoverF]
      rfl
    let capHomF : C(↥sDomF, XU) :=
      ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩
    let annRestrictF : C(↥tDomF, unitInterval × ↥annF) :=
      ⟨fun p => (p.val.1, ⟨p.val.2, p.property⟩),
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
            (fun p => p.property))⟩
    let annPieceF : C(↥tDomF, XU) := annHomF.comp annRestrictF
    have hagreeF :
        ∀ p (hs : p ∈ sDomF) (ht : p ∈ tDomF),
          capHomF ⟨p, hs⟩ = annPieceF ⟨p, ht⟩ := by
      intro p hs ht
      let x : ↥annF := ⟨p.2, ht⟩
      have hseam : (parF x).2.val = 1 := hAnnCapF x hs
      have hp : paramF (p.1, x) = parF x := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (1 - (p.1 : ℝ)) * ((parF x).2 : ℝ) + (p.1 : ℝ) =
            ((parF x).2 : ℝ)
          rw [hseam]
          nlinarith
      apply heU
      change eU p.2 = eU (annHomF (p.1, x))
      exact ((hann_evalF (p.1, x)).trans
        ((congrArg F hp).trans (hparF x))).symm
    obtain ⟨HF, hHFcap, hHFann⟩ :=
      closedPaste_two sDomF tDomF hsDomF htDomF hcoverDomF
        capHomF annPieceF hagreeF
    have hcoverPointF (x : XU) : x ∈ capF ∨ x ∈ annF := by
      have hx : x ∈ capF ∪ annF := by rw [hcoverF]; trivial
      exact hx
    have hHFzero (x : XU) : HF (0, x) = x := by
      rcases hcoverPointF x with hx | hx
      · have hh := hHFcap ⟨(0, x), hx⟩
        change HF (0, x) = x at hh
        exact hh
      · let xa : ↥annF := ⟨x, hx⟩
        have hh := hHFann ⟨(0, x), hx⟩
        change HF (0, x) = annHomF (0, xa) at hh
        exact hh.trans (hann_zeroF xa)
    have hHFone_range (x : XU) : HF (1, x) ∈ Set.range incF := by
      change HF (1, x) ∈ capF
      rcases hcoverPointF x with hx | hx
      · have hh := hHFcap ⟨(1, x), hx⟩
        change HF (1, x) = x at hh
        exact hh.symm ▸ hx
      · let xa : ↥annF := ⟨x, hx⟩
        have hh := hHFann ⟨(1, x), hx⟩
        change HF (1, x) = annHomF (1, xa) at hh
        have hend : (paramF (1, xa)).2.val = 1 := by
          change (1 - (1 : ℝ)) * ((parF xa).2 : ℝ) + (1 : ℝ) = 1
          norm_num
        have hmem : annHomF (1, xa) ∈ capF :=
          hEndCapF (paramF (1, xa)) (annHomF (1, xa))
            (hann_evalF (1, xa)) hend
        exact hh.symm ▸ hmem
    let endF : C(XU, XU) :=
      ⟨fun x => HF (1, x),
        HF.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let endRangeF : C(XU, Set.range incF) :=
      ⟨fun x => ⟨endF x, hHFone_range x⟩,
        endF.continuous.subtype_mk hHFone_range⟩
    let retF : C(XU, CapF) :=
      (⟨hincF.toHomeomorph.symm, hincF.toHomeomorph.symm.continuous⟩ :
        C(Set.range incF, CapF)).comp endRangeF
    have hretF (x : XU) : incF (retF x) = HF (1, x) := by
      change incF (hincF.toHomeomorph.symm (endRangeF x)) = (endRangeF x).val
      have hh :=
        congrArg (fun q : Set.range incF => q.val)
          (hincF.toHomeomorph.apply_symm_apply (endRangeF x))
      simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe] using hh
    let homF :
        ContinuousMap.Homotopy (ContinuousMap.id XU) (incF.comp retF) :=
      { toContinuousMap := HF
        map_zero_left := hHFzero
        map_one_left := fun x => (hretF x).symm }
    exact ⟨retF, ⟨homF.symm⟩⟩

  have hRightS :
      ∃ retS : C(XV, CapS),
        (incS.comp retS).Homotopic (ContinuousMap.id XV) := by
    let capProdS : Set (unitInterval × XV) := Prod.snd ⁻¹' capS
    let annProdS : Set (unitInterval × XV) := Prod.snd ⁻¹' annS
    have hcapProdS : IsClosed capProdS :=
      hcapS.preimage continuous_snd
    have hannProdS : IsClosed annProdS :=
      hannS.preimage continuous_snd
    have hcoverPointS (x : XV) : x ∈ capS ∨ x ∈ annS := by
      change x ∈ capS ∪ annS
      rw [hcoverS]
      trivial
    have hprodCoverS : capProdS ∪ annProdS = Set.univ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _
        exact hcoverPointS x.2
    let parProdS : C(↥annProdS, A) :=
      ⟨fun x => parS ⟨x.val.2, x.property⟩,
        parS.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
            (fun x => x.property))⟩
    have htimeS :
        Continuous (fun x : ↥annProdS => (x.val.1 : ℝ)) :=
      continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)
    have hradiusS :
        Continuous (fun x : ↥annProdS => (parProdS x).2.val) :=
      continuous_subtype_val.comp
        (continuous_snd.comp parProdS.continuous)
    let radiusMoveS : C(↥annProdS, ℝ) :=
      ⟨fun x => (1 - (x.val.1 : ℝ)) * (parProdS x).2.val -
          (x.val.1 : ℝ),
        ((continuous_const.sub htimeS).mul hradiusS).sub htimeS⟩
    have hmoveBoundsS (t : unitInterval) (a : A) :
        (1 - (t : ℝ)) * a.2.val - (t : ℝ) ∈
          Set.Icc (-1 : ℝ) 1 := by
      have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
      have hlo : 0 ≤ a.2.val + 1 := by linarith [a.2.property.1]
      have hhi : 0 ≤ 1 - a.2.val := by linarith [a.2.property.2]
      have hmullo := mul_nonneg ht hlo
      have hmulhi := mul_nonneg ht hhi
      constructor <;> nlinarith [t.property.1]
    let collapseS : C(↥annProdS, A) :=
      ⟨fun x => ((parProdS x).1,
          ⟨radiusMoveS x, hmoveBoundsS x.val.1 (parProdS x)⟩),
        (continuous_fst.comp parProdS.continuous).prodMk
          (radiusMoveS.continuous.subtype_mk
            (fun x => hmoveBoundsS x.val.1 (parProdS x)))⟩
    have hcollapseLtS (x : ↥annProdS) :
        (collapseS x).2.val < (1 / 2 : ℝ) := by
      have hlo : 0 ≤ (parProdS x).2.val + 1 := by
        linarith [(parProdS x).2.property.1]
      have hmul := mul_nonneg x.val.1.property.1 hlo
      have hle : (collapseS x).2.val ≤ (parProdS x).2.val := by
        change (1 - (x.val.1 : ℝ)) * (parProdS x).2.val -
          (x.val.1 : ℝ) ≤ (parProdS x).2.val
        nlinarith
      exact lt_of_le_of_lt hle
        (hparS_lt ⟨x.val.2, x.property⟩)
    let annProdMapS : C(↥annProdS, XV) :=
      ⟨fun x => ⟨jA (ULift.up (collapseS x)),
          (hAV (ULift.up (collapseS x))).2 (hcollapseLtS x)⟩,
        (hJA.continuous.comp
          (continuous_uliftUp.comp collapseS.continuous)).subtype_mk
            (fun x =>
              (hAV (ULift.up (collapseS x))).2 (hcollapseLtS x))⟩
    have hannImageS (x : ↥annProdS) :
        eV (annProdMapS x) = F (collapseS x) := by
      change iSigma (jA (ULift.up (collapseS x))) = F (collapseS x)
      exact hJAEq (ULift.up (collapseS x))
    let capProdMapS : C(↥capProdS, XV) :=
      ⟨fun x => x.val.2, continuous_snd.comp continuous_subtype_val⟩
    have hglueS :
        ∀ x (hx : x ∈ capProdS) (hy : x ∈ annProdS),
          capProdMapS ⟨x, hx⟩ = annProdMapS ⟨x, hy⟩ := by
      intro x hx hy
      apply heV
      change eV x.2 = eV (annProdMapS ⟨x, hy⟩)
      rw [hannImageS]
      have hr : (parS ⟨x.2, hy⟩).2.val = -1 :=
        hAnnCapS ⟨x.2, hy⟩ hx
      have hcollapse :
          collapseS ⟨x, hy⟩ = parS ⟨x.2, hy⟩ := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (1 - (x.1 : ℝ)) * (parS ⟨x.2, hy⟩).2.val -
            (x.1 : ℝ) = (parS ⟨x.2, hy⟩).2.val
          rw [hr]
          ring
      rw [hcollapse]
      exact (hparS ⟨x.2, hy⟩).symm
    obtain ⟨H, hHcap, hHann⟩ :=
      closedPaste_two capProdS annProdS hcapProdS hannProdS
        hprodCoverS capProdMapS annProdMapS hglueS
    have hHfixS (t : unitInterval) (x : XV) (hx : x ∈ capS) :
        H (t, x) = x :=
      hHcap ⟨(t, x), hx⟩
    have hHzeroS (x : XV) : H (0, x) = x := by
      rcases hcoverPointS x with hx | hx
      · exact hHfixS 0 x hx
      · calc
          H (0, x) = annProdMapS ⟨(0, x), hx⟩ :=
            hHann ⟨(0, x), hx⟩
          _ = x := by
            apply heV
            rw [hannImageS]
            have hcollapse :
                collapseS ⟨(0, x), hx⟩ = parS ⟨x, hx⟩ := by
              apply Prod.ext
              · rfl
              · apply Subtype.ext
                change (1 - (0 : ℝ)) * (parS ⟨x, hx⟩).2.val -
                  (0 : ℝ) = (parS ⟨x, hx⟩).2.val
                ring
            rw [hcollapse]
            exact hparS ⟨x, hx⟩
    have hHoneCapS (x : XV) : H (1, x) ∈ capS := by
      rcases hcoverPointS x with hx | hx
      · rw [hHfixS 1 x hx]
        exact hx
      · rw [hHann ⟨(1, x), hx⟩]
        apply hEndCapS (collapseS ⟨(1, x), hx⟩)
          (annProdMapS ⟨(1, x), hx⟩)
        · exact hannImageS ⟨(1, x), hx⟩
        · change (1 - (1 : ℝ)) * (parS ⟨x, hx⟩).2.val -
            (1 : ℝ) = -1
          ring
    let endMapS : C(XV, XV) :=
      ⟨fun x => H (1, x),
        H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let endRangeS : C(XV, ↥capS) :=
      ⟨fun x => ⟨endMapS x, hHoneCapS x⟩,
        endMapS.continuous.subtype_mk (fun x => hHoneCapS x)⟩
    let capHomeoS : CapS ≃ₜ ↥capS := hincS.toHomeomorph
    let retS : C(XV, CapS) :=
      ⟨fun x => capHomeoS.symm (endRangeS x),
        capHomeoS.symm.continuous.comp endRangeS.continuous⟩
    have hretS (x : XV) : incS (retS x) = H (1, x) := by
      have h := congrArg Subtype.val
        (capHomeoS.apply_symm_apply (endRangeS x))
      change incS (retS x) = H (1, x) at h
      exact h
    let homS :
        (ContinuousMap.id XV).Homotopy (incS.comp retS) :=
      { toContinuousMap := H
        map_zero_left := hHzeroS
        map_one_left := fun x => (hretS x).symm }
    exact ⟨retS, ⟨homS.symm⟩⟩
  obtain ⟨retF, hRetF⟩ := hRightF
  obtain ⟨retS, hRetS⟩ := hRightS
  exact ⟨incF, retF, (fun _ => rfl), hRetF,
    incS, retS, (fun _ => rfl), hRetS⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaCapRightHomotopies
