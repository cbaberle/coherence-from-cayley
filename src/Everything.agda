{-# OPTIONS --without-K #-}

-- Every module that does not need two-level type theory, folder by folder
-- in reading order.  Check with:  agda Everything.agda
module Everything where

-- Axioms. The four postulates, and the few definitions needed to state them:
-- function extensionality and univalence, the parametricity axiom, and
-- function extensionality for outer equality.
import Cayley.Axioms.Basics
import Cayley.Axioms.Parametricity
import Cayley.Axioms.Univalence

-- Foundations. Paths, equivalences, propositions, iterated identity types,
-- and the first consequence of the parametricity axiom.
import Cayley.Foundations.Prelude
import Cayley.Foundations.Equivalences
import Cayley.Foundations.Propositions
import Cayley.Foundations.IteratedIdentity
import Cayley.Foundations.Parametricity
import Cayley.Foundations.SigmaSplitting

-- Collage. The collage of a map, the hom operator, glue types, and the
-- structure-homomorphism principles.
import Cayley.Collage.Base
import Cayley.Collage.Hom
import Cayley.Collage.ConeContraction
import Cayley.Collage.HomSigma
import Cayley.Collage.HomomorphismPrinciple
import Cayley.Collage.Glue
import Cayley.Collage.HomSigmaNatural
import Cayley.Collage.HomomorphismPrincipleBinary
import Cayley.Collage.HomomorphismPrincipleFunctions
import Cayley.Collage.GlueEnds

-- Recursion. The recursion step, oracles, and the canonical tower; Ax∞ as a
-- theorem, and what becomes of it under weak excluded middle; the cutoffs;
-- the Prop-null types.
import Cayley.Recursion.Step
import Cayley.Recursion.UniformUniverse
import Cayley.Recursion.Oracles
import Cayley.Recursion.TowerUniqueness
import Cayley.Recursion.TowerUniquenessClassical
import Cayley.Recursion.CanonicalTower
import Cayley.Recursion.PropNullTypes
import Cayley.Recursion.Structures
import Cayley.Recursion.Cutoffs
import Cayley.Recursion.CutoffsWords

-- LowLevels. Correctness at level 1, a check of the general homomorphism
-- principle against it, and why oracles are polymorphic in the type of
-- objects.
import Cayley.LowLevels.Level1
import Cayley.LowLevels.FixedObjectsObstruction
import Cayley.LowLevels.GlueCompositionLaws
import Cayley.LowLevels.PolymorphicLoops

-- LowLevels/Level2. Correctness at level 2.
import Cayley.LowLevels.Level2.Oracle
import Cayley.LowLevels.Level2.Base
import Cayley.LowLevels.Level2.Explicit
import Cayley.LowLevels.Level2.AssociatorTransport
import Cayley.LowLevels.Level2.GlueAssociators
import Cayley.LowLevels.Level2.CoreLemma
import Cayley.LowLevels.Level2.Correctness

-- LowLevels/Level3. Correctness at level 3: its core lemma, its two clauses,
-- and the evaluation of J₄ to Mac Lane's K₅.
import Cayley.LowLevels.Level3.GluePaths
import Cayley.LowLevels.Level3.CollageAssociators
import Cayley.LowLevels.Level3.IdentityPrinciple1
import Cayley.LowLevels.Level3.Base0
import Cayley.LowLevels.Level3.Multiplihedron
import Cayley.LowLevels.Level3.Pentagonators
import Cayley.LowLevels.Level3.Base1
import Cayley.LowLevels.Level3.FibrePoints
import Cayley.LowLevels.Level3.MacLaneK5
import Cayley.LowLevels.Level3.PointwisePaths
import Cayley.LowLevels.Level3.EndProjections
import Cayley.LowLevels.Level3.IdentityPrinciple2
import Cayley.LowLevels.Level3.MultiplihedronValues
import Cayley.LowLevels.Level3.Base2
import Cayley.LowLevels.Level3.MultiplihedronFaces
import Cayley.LowLevels.Level3.TopEnd
import Cayley.LowLevels.Level3.Base2Opaque
import Cayley.LowLevels.Level3.BottomEnd
import Cayley.LowLevels.Level3.CanonicalPoints
import Cayley.LowLevels.Level3.BaseFibration
import Cayley.LowLevels.Level3.CoreLemma1
import Cayley.LowLevels.Level3.Clause1
import Cayley.LowLevels.Level3.CoreLemma2
import Cayley.LowLevels.Level3.CoreLemma3
import Cayley.LowLevels.Level3.Oracle2
import Cayley.LowLevels.Level3.Clause2Ingredients
import Cayley.LowLevels.Level3.CoreLemma
import Cayley.LowLevels.Level3.Clause2
import Cayley.LowLevels.Level3.ClauseCompatibility
import Cayley.LowLevels.Level3.Coordinates
import Cayley.LowLevels.Level3.Correctness
import Cayley.LowLevels.Level3.Oracle3

-- LowLevels/Cells. K₄, K₅, and K₆ computed by hand from the Cayley
-- translation, and their facets.
import Cayley.LowLevels.Cells.Facets
import Cayley.LowLevels.Cells.Squares
import Cayley.LowLevels.Cells.K4K5K6
import Cayley.LowLevels.Cells.FacetsK6
import Cayley.LowLevels.Cells.K5FromK4
import Cayley.LowLevels.Cells.K5Comparison
import Cayley.LowLevels.Cells.Correctness

-- Instances. Semigroups, set-valued graphs, and semi-simplicial types, with
-- their levelwise-set and levelwise-groupoid parts.
import Cayley.Instances.SemiSimplicialTypes
import Cayley.Instances.Semigroups
import Cayley.Instances.SetValuedGraphs
import Cayley.Instances.FamilyHomsLevel1
import Cayley.Instances.SimplexStructure
import Cayley.Instances.SemiSimplicialSets
import Cayley.Instances.SemiSimplicialGroupoids
import Cayley.Instances.FamilyHomsLevel2

-- Comparison/DependentSide. Thinnings, and the dependent tower Dep≤ N in
-- every degree.
import Cayley.Comparison.DependentSide.Layers
import Cayley.Comparison.DependentSide.Thinnings

-- Comparison/CayleySide. SST≤ N in every degree, rewritten as pointwise
-- data.
import Cayley.Comparison.CayleySide.TruncatedData
import Cayley.Comparison.CayleySide.TruncatedTypes

-- Comparison/LowDegrees. The comparison by hand for N ≤ 4. `Main` shows that
-- the every-degree tower agrees with the explicit ones.
import Cayley.Comparison.LowDegrees.TruncatedData1
import Cayley.Comparison.LowDegrees.Degree2
import Cayley.Comparison.LowDegrees.ThinningGraph

-- Comparison/LowDegrees/Degree3. The comparison for N = 3: the boundary of a
-- tetrahedron.
import Cayley.Comparison.LowDegrees.Degree3.CayleySide
import Cayley.Comparison.LowDegrees.Degree3.DependentSide
import Cayley.Comparison.LowDegrees.Degree3.FaceLemmas
import Cayley.Comparison.LowDegrees.Degree3.Cones
import Cayley.Comparison.LowDegrees.Degree3.ConesContracted
import Cayley.Comparison.LowDegrees.Degree3.Main

-- Comparison/LowDegrees/Degree4. The comparison for N = 4: the boundary of a
-- 4-simplex, and the levelwise 2-types.
import Cayley.Comparison.LowDegrees.Degree4.PointwiseTransport
import Cayley.Comparison.LowDegrees.Degree4.Regroupings
import Cayley.Comparison.LowDegrees.Degree4.CubeLemma
import Cayley.Comparison.LowDegrees.Degree4.FlagCube
import Cayley.Comparison.LowDegrees.Degree4.FaceContraction
import Cayley.Comparison.LowDegrees.Degree4.FlagCubes
import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones
import Cayley.Comparison.LowDegrees.Degree4.StrictCube
import Cayley.Comparison.LowDegrees.Degree4.ThinningPentagonator
import Cayley.Comparison.LowDegrees.Degree4.Enumerations
import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource
import Cayley.Comparison.LowDegrees.Degree4.TransportedCones
import Cayley.Comparison.LowDegrees.Degree4.TruncatedData2
import Cayley.Comparison.LowDegrees.Degree4.DependentSide
import Cayley.Comparison.LowDegrees.Degree4.PlainCube
import Cayley.Comparison.LowDegrees.Degree4.TransportedConesAgree
import Cayley.Comparison.LowDegrees.Degree4.TransportedConesClosed
import Cayley.Comparison.LowDegrees.Degree4.ConesByDegree
import Cayley.Comparison.LowDegrees.Degree4.Tetrahedron
import Cayley.Comparison.LowDegrees.Degree4.LowFaces
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCD
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABCE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronABDE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronACDE
import Cayley.Comparison.LowDegrees.Degree4.TetrahedronBCDE
import Cayley.Comparison.LowDegrees.Degree4.Cones
import Cayley.Comparison.LowDegrees.Degree4.CayleySide
import Cayley.Comparison.LowDegrees.Degree4.SemiSimplicial2Types
import Cayley.Comparison.LowDegrees.Degree4.CayleySideClosed
import Cayley.Comparison.LowDegrees.Degree4.TopDegree
import Cayley.Comparison.LowDegrees.Degree4.CayleyAssembly
import Cayley.Comparison.LowDegrees.Degree4.Main

-- Comparison/Assembly. The induction on N over an interface: peeling off the
-- top simplices, and splitting a cone face by face.
import Cayley.Comparison.Assembly.FaceStep
import Cayley.Comparison.Assembly.ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs
import Cayley.Comparison.Assembly.LevelZeroSplit

-- Comparison/Naturality/TopParts. Hypothesis (R2): the part at the top
-- object is a product over the top simplices.
import Cayley.Comparison.Naturality.TopParts.Counit

-- Comparison/Naturality/SecondPeel. (R1) for the second peel, and the split
-- hypotheses with everything but the cube filled in.
import Cayley.Comparison.Naturality.SecondPeel.PathLemmas

-- Comparison/Model/Uniqueness. A cell in the model is determined by its
-- restriction to a smaller face.
import Cayley.Comparison.Model.Uniqueness.FundamentalTheorem

-- Comparison/Coherence/Loops. The parametricity axiom makes the relevant
-- polymorphic loops trivial.
import Cayley.Comparison.Coherence.Loops.Step01

-- Comparison/Coherence/Lower. The relation of the next level splits into the
-- one below and the new part, given that it keeps labels.
import Cayley.Comparison.Coherence.Lower.Step01

-- Comparison/Cube/ChainModels. The simplicial model at the three chains.
import Cayley.Comparison.Cube.ChainModels.ContextTetrahedra

-- Comparison/Cube/TowerState. What the induction carries from one level to
-- the next, at the cube's own graphs.
import Cayley.Comparison.Cube.TowerState.Step01
import Cayley.Comparison.Cube.TowerState.Step03
import Cayley.Comparison.Cube.TowerState.Step04
import Cayley.Comparison.Cube.TowerState.Step05

-- Comparison/Cube/SharedFace. The two tetrahedra agree on the face they
-- share.
import Cayley.Comparison.Cube.SharedFace.Step01

-- Comparison/Cube/GivenWedges. The two given apex faces of chain 1, and
-- their level steps.
import Cayley.Comparison.Cube.GivenWedges.Step01
import Cayley.Comparison.Cube.GivenWedges.Step02
import Cayley.Comparison.Cube.GivenWedges.Step03

-- Comparison/Cube/ContextWedges. The given faces of chains 1 and 2 over a
-- context and how their edges agree, with the general lemmas that chain 3
-- also uses.
import Cayley.Comparison.Cube.ContextWedges.Step17

-- Comparison/Cube/CoherenceState. The coherence condition on states, and its
-- step.
import Cayley.Comparison.Cube.CoherenceState.Step01

-- Comparison/Cube/LastLevel. The last level of the cube. `Main` gives the
-- comparison over six remaining inputs.
import Cayley.Comparison.Cube.LastLevel.Step17

-- Comparison/Cube/Horns. Horns extended by one edge, and how they are read;
-- shared by the chains.
import Cayley.Comparison.Cube.Horns.Step14
import Cayley.Comparison.Cube.Horns.Step19

-- Comparison/Cube/Chain3. Chain 3, which supplies the face (L, U, T′) that
-- chain 2 needs, and the step of that face.
import Cayley.Comparison.Cube.Chain3.Step10
