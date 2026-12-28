# Scope of the graph theorem

- The family has unbounded order. There is no assertion at every prescribed vertex count. Arbitrary padding can invalidate the proper-deletion argument.
- The exact split is unique among single vertex coordinates from the clique relaxation. Arbitrary integral directions are a different question. After the proper hulls and clique rows are imposed, every vertex split works.
- The price cap bounds the absolute value of each signed integer coefficient initially. Subsequent directions are unrestricted. Arbitrary rational rescaling would invalidate that interpretation.
- The proof uses 131 groups, retaining unused matching slots as nonempty partitions of the jobs. The simpler unpadded variant and a sparse graph extension are outside this article.
- The matching upper estimate is attributed to an external preprint. The lower proof stands independently. No upper proof is claimed in Lean.
- The randomised construction samples a graph with a stated failure bound. The proof gives no efficient test that a particular draw succeeded. The sampling guarantee and sharper size count are mathematical arguments outside the formal certificate.
- Order of growth gives no useful estimate of computational effort on ordinary instances. At the surviving point the violation divided by the right-hand side is $2^{-3m}$. The grouped construction even permits direct optimisation by considering the marker and the active group.
